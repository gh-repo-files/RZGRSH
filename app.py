# -*- coding: utf-8 -*-
"""
RZGRSH — сайт-рандомайзер розыгрышей.
Локальный запуск: python app.py  →  http://127.0.0.1:5000
Хостинг (Netrun и др.): запускается через gunicorn, порт из переменной PORT,
данные хранятся в /data.

Аккаунты организаторов: обязательный вход по имени (уникальному) и паролю
(по желанию). Одна страница входа: по умолчанию «Вход», снизу ссылка
«Создать аккаунт». Кнопка «Выйти» в шапке полностью завершает сессию.
"""

import csv
import hashlib
import hmac
import io
import os
import re
import secrets
import sqlite3
import random
import unicodedata
from collections import Counter
from datetime import datetime, timedelta

from flask import (Flask, g, request, redirect, url_for, flash, Response,
                   abort, render_template_string, send_from_directory)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))

DATA_DIR = "/data"
if not (os.path.isdir(DATA_DIR) and os.access(DATA_DIR, os.W_OK)):
    DATA_DIR = BASE_DIR

DB_PATH = os.path.join(DATA_DIR, "rzgrsh.db")
UPLOAD_DIR = os.path.join(DATA_DIR, "uploads")
os.makedirs(UPLOAD_DIR, exist_ok=True)

app = Flask(__name__)


def load_or_create_secret():
    if os.environ.get("RZGRSH_SECRET"):
        return os.environ["RZGRSH_SECRET"]
    key_path = os.path.join(DATA_DIR, "secret_key")
    try:
        if os.path.isfile(key_path):
            with open(key_path) as f:
                s = f.read().strip()
                if s:
                    return s
        key = secrets.token_hex(32)
        with open(key_path, "w") as f:
            f.write(key)
        return key
    except Exception:
        return secrets.token_hex(32)


app.secret_key = load_or_create_secret()
app.jinja_env.autoescape = True
app.config["MAX_CONTENT_LENGTH"] = 8 * 1024 * 1024

# ----------------------------------------------------------------------------
# Чёрный список слов: мат, оскорбления, национальные оскорбления,
# наркотики, реклама азартных игр. Расширить можно просто дописав слова.
# ----------------------------------------------------------------------------

STOP_CYR_SUBSTR = [
    "хуй", "хуя", "хуе", "хуи", "хуё",
    "пизд", "пезд",
    "бля",
    "ебать", "ёбать", "ебаш", "ёбаш", "ебан", "ёбан", "ебач", "ёбач",
    "заеб", "выеб", "уеба", "уеби", "поеба", "поеби",
    "пидор", "пидар", "гандон", "гондон",
    "мудак", "мудил", "мудё",
    "сука", "дроч", "залуп", "шлюх", "мраз", "гнида",
    "тварь", "сволочь", "идиот", "идиотк", "дебил", "кретин",
    "ублюдок", "урод", "уродин",
    "чурка", "ниггер", "москал", "кацап",
    "кокаин", "гашиш", "амфетамин", "мефедрон", "метадон",
    "эфедрин", "марихуан", "спайс", "экстези",
    "казино", "букмекер",
]

STOP_LAT_SUBSTR = [
    "fuck", "bitch", "shit", "asshole", "bastard", "cunt", "whore", "slut",
    "nigger", "nigg", "faggot", "retard", "dumbass",
    "hui", "pizd", "blyad", "blyat", "ebat", "eban", "pidor", "mudak",
    "churka", "moskal", "katsap",
    "heroin", "cocaine", "mephedrone", "methamphetamine", "amphetamine",
    "hashish", "casino", "bookmaker",
]

STOP_WORDS_SUBSTR = tuple(STOP_CYR_SUBSTR + STOP_LAT_SUBSTR)

STOP_WORDS_TOKEN = frozenset([
    "хач", "жид", "лох", "чмо", "нигер", "хохол", "крек", "конопля",
    "сучка", "дурак", "тупица", "героин", "meth",
])

_MASK_MAP = {
    "@": ("а", "у", "д", "о"), "*": ("у", "а"), "#": ("ч", "н"),
    "$": ("с",), "%": ("х", "к"), "&": ("с", "и"),
    "0": ("о",), "6": ("б", "и"), "3": ("з", "е"), "1": ("и", "л"),
    "4": ("ч", "а"),
}

_LAT2CYR = {
    "a": "а", "b": "б", "c": "с", "d": "д", "e": "е", "g": "г", "h": "х",
    "i": "и", "j": "й", "k": "к", "l": "л", "m": "м", "n": "н", "o": "о",
    "p": "п", "q": "к", "r": "р", "s": "с", "t": "т", "u": "у", "v": "в",
    "x": "х", "y": "у", "z": "з",
}

_CYR2LAT = {
    "а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ж": "zh",
    "з": "z", "и": "i", "й": "i", "к": "k", "л": "l", "м": "m", "н": "n",
    "о": "o", "п": "p", "р": "r", "с": "s", "т": "t", "у": "u", "ф": "f",
    "х": "h", "ц": "c", "ч": "ch", "ш": "sh", "щ": "sh", "ъ": "", "ы": "y",
    "ь": "", "э": "e", "ю": "yu", "я": "ya",
}


def _to_lat(s):
    return "".join(_CYR2LAT.get(ch, ch) for ch in s)


def _squash(s, to_lat=False):
    out = []
    for ch in s:
        c = ch
        if to_lat:
            c = _CYR2LAT.get(c, c)
        elif c in _LAT2CYR:
            c = _LAT2CYR[c]
        if c.isalpha():
            out.append(c)
    return "".join(out)


def _norm_variants(text):
    """Варианты текста для проверки: пробелы и знаки препинания убраны,
    подделанные буквы (@, *, 6...) заменены на возможные настоящие."""
    t = unicodedata.normalize("NFKC", str(text)).lower().replace("ё", "е")
    idxs = [i for i, ch in enumerate(t) if ch in _MASK_MAP]
    combos = 1
    for i in idxs:
        combos *= len(_MASK_MAP[t[i]])
        if combos > 64:
            break
    if combos > 64:
        chars = list(t)
        for i in idxs:
            chars[i] = _MASK_MAP[t[i]][0]
        variants = ["".join(chars)]
    else:
        variants = [t]
        for i in idxs:
            opts = _MASK_MAP[t[i]]
            variants = [v[:i] + o + v[i + 1:] for v in variants for o in opts]
    res = []
    for v in variants:
        res.append(_squash(v, to_lat=False))
        res.append(_squash(v, to_lat=True))
    return res


def forbid_text(text):
    if not text:
        return False
    for v in _norm_variants(text):
        for w in STOP_WORDS_SUBSTR:
            if w in v:
                return True
    for tok in set(re.findall(r"[а-яёa-z]+", str(text).lower())):
        if tok in STOP_WORDS_TOKEN or _to_lat(tok) in STOP_WORDS_TOKEN:
            return True
    return False

# --- Конец чёрного списка ---------------------------------------------------

# ----------------------------------------------------------------------------
# База данных
# ----------------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    name         TEXT,
    name_lower   TEXT UNIQUE,
    pass_hash    TEXT,
    created_at   TEXT
);
CREATE TABLE IF NOT EXISTS giveaways (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    token        TEXT UNIQUE,
    admin_token  TEXT UNIQUE,
    owner_device TEXT,
    owner_user_id INTEGER,
    title        TEXT,
    description  TEXT,
    prize        TEXT,
    prize_count  INTEGER DEFAULT 1,
    end_time     TEXT,
    button_text  TEXT,
    image        TEXT,
    created_at   TEXT,
    finished     INTEGER DEFAULT 0,
    finished_at  TEXT
);
CREATE TABLE IF NOT EXISTS participants (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    giveaway_id INTEGER,
    name        TEXT,
    device_id   TEXT,
    joined_at   TEXT
);
CREATE TABLE IF NOT EXISTS winners (
    id             INTEGER PRIMARY KEY AUTOINCREMENT,
    giveaway_id    INTEGER,
    participant_id INTEGER,
    place          INTEGER
);
CREATE TABLE IF NOT EXISTS ratings (
    id             INTEGER PRIMARY KEY AUTOINCREMENT,
    giveaway_id    INTEGER,
    participant_id INTEGER,
    device_id      TEXT,
    name           TEXT,
    stars          INTEGER,
    review         TEXT,
    created_at     TEXT
);
CREATE TABLE IF NOT EXISTS banned (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    giveaway_id INTEGER,
    device_id   TEXT
);
CREATE UNIQUE INDEX IF NOT EXISTS idx_users_namelower ON users(name_lower);
CREATE INDEX IF NOT EXISTS idx_participants_gid ON participants(giveaway_id);
CREATE INDEX IF NOT EXISTS idx_participants_dev ON participants(giveaway_id, device_id);
CREATE INDEX IF NOT EXISTS idx_ratings_gid      ON ratings(giveaway_id);
CREATE INDEX IF NOT EXISTS idx_winners_gid      ON winners(giveaway_id);
CREATE INDEX IF NOT EXISTS idx_banned_gid       ON banned(giveaway_id, device_id);
"""

EXPECTED_COLUMNS = {
    "giveaways": {
        "id": "INTEGER", "token": "TEXT", "admin_token": "TEXT",
        "owner_device": "TEXT", "owner_user_id": "INTEGER",
        "title": "TEXT", "description": "TEXT", "prize": "TEXT",
        "prize_count": "INTEGER DEFAULT 1", "end_time": "TEXT",
        "button_text": "TEXT", "image": "TEXT", "created_at": "TEXT",
        "finished": "INTEGER DEFAULT 0", "finished_at": "TEXT",
    },
    "participants": {
        "id": "INTEGER", "giveaway_id": "INTEGER", "name": "TEXT",
        "device_id": "TEXT", "joined_at": "TEXT",
    },
    "winners": {
        "id": "INTEGER", "giveaway_id": "INTEGER",
        "participant_id": "INTEGER", "place": "INTEGER",
    },
    "ratings": {
        "id": "INTEGER", "giveaway_id": "INTEGER",
        "participant_id": "INTEGER", "device_id": "TEXT", "name": "TEXT",
        "stars": "INTEGER", "review": "TEXT", "created_at": "TEXT",
    },
    "banned": {"id": "INTEGER", "giveaway_id": "INTEGER", "device_id": "TEXT"},
}


def init_db():
    conn = sqlite3.connect(DB_PATH)
    try:
        conn.execute("PRAGMA journal_mode=WAL")
        conn.executescript(SCHEMA)
        for table, cols in EXPECTED_COLUMNS.items():
            existing = {r[1] for r in conn.execute(f"PRAGMA table_info({table})")}
            for col, decl in cols.items():
                if col not in existing:
                    conn.execute(f"ALTER TABLE {table} ADD COLUMN {col} {decl}")
        conn.commit()
    finally:
        conn.close()


init_db()


def get_db():
    if "db" not in g:
        db = sqlite3.connect(DB_PATH)
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA busy_timeout=5000")
        g.db = db
    return g.db


@app.teardown_appcontext
def close_db(exc):
    db = g.pop("db", None)
    if db is not None:
        db.close()


# ----------------------------------------------------------------------------
# Пароли и сессии
# ----------------------------------------------------------------------------

def hash_password(pw):
    salt = secrets.token_hex(16)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"), salt.encode("utf-8"),
                            200_000).hex()
    return f"{salt}${h}"


def check_password(pw, stored):
    try:
        salt, h = str(stored).split("$", 1)
    except (ValueError, AttributeError):
        return False
    try:
        calc = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"),
                                   salt.encode("utf-8"), 200_000).hex()
        return hmac.compare_digest(calc, h)
    except Exception:
        return False


def _hmac_of(data):
    key = app.secret_key if isinstance(app.secret_key, bytes) \
        else app.secret_key.encode("utf-8")
    return hmac.new(key, data, hashlib.sha256).hexdigest()


def sign_session(uid):
    msg = str(uid).encode("utf-8")
    return f"{uid}.{_hmac_of(msg)}"


def parse_session(raw):
    if not raw or "." not in raw:
        return None
    uid_s, sig = raw.split(".", 1)
    if not hmac.compare_digest(_hmac_of(uid_s.encode("utf-8")), sig):
        return None
    try:
        return int(uid_s)
    except ValueError:
        return None


# ----------------------------------------------------------------------------
# Утилиты
# ----------------------------------------------------------------------------

def safe(row, key, default=None):
    if row is None:
        return default
    try:
        if key in row.keys():
            return row[key]
    except Exception:
        pass
    return default


def to_dict(row):
    if row is None:
        return {}
    try:
        return dict(row)
    except Exception:
        return {}


def to_int(value, default=0):
    try:
        return int(str(value).strip())
    except (TypeError, ValueError):
        return default


def parse_dt(s):
    if not s:
        return None
    s = str(s).strip()
    try:
        return datetime.fromisoformat(s)
    except ValueError:
        pass
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%d.%m.%Y %H:%M"):
        try:
            return datetime.strptime(s, fmt)
        except ValueError:
            continue
    return None


def fmt_dt(s):
    d = parse_dt(s)
    return d.strftime("%d.%m.%Y %H:%M") if d else (str(s) if s else "—")


app.jinja_env.filters["dt"] = fmt_dt

NAME_RE = re.compile(r"^[А-Яа-яЁёA-Za-z\- ]{2,80}$")
LOGIN_RE = re.compile(r"^[А-Яа-яЁёA-Za-z0-9_\- ]{2,40}$")

FORBIDDEN_MSG = ("Обнаружено запрещённое слово — перепишите текст без мата, "
                 "оскорблений и упоминаний незаконного")


def save_image(fileobj):
    if fileobj is None or not fileobj.filename:
        return None
    ext = os.path.splitext(fileobj.filename)[1].lower()
    if ext not in (".jpg", ".jpeg", ".png", ".gif", ".webp"):
        return None
    name = secrets.token_hex(8) + ext
    try:
        fileobj.save(os.path.join(UPLOAD_DIR, name))
        return name
    except Exception:
        return None


def delete_image(name):
    if not name:
        return
    path = os.path.join(UPLOAD_DIR, os.path.basename(name))
    try:
        if os.path.isfile(path):
            os.remove(path)
    except OSError:
        pass


def stars_str(v):
    s = max(0, min(to_int(v, 0), 5))
    return "★" * s + "☆" * (5 - s) if s else "—"


def get_participants(conn, gid):
    out = []
    for p in conn.execute("SELECT * FROM participants WHERE giveaway_id=? "
                          "ORDER BY id", (gid,)).fetchall():
        out.append(to_dict(p))
    return out


def get_reviews(conn, gid):
    out = []
    for rv in conn.execute("SELECT * FROM ratings WHERE giveaway_id=? "
                           "ORDER BY created_at DESC", (gid,)).fetchall():
        d = to_dict(rv)
        d["stars_str"] = stars_str(d.get("stars"))
        out.append(d)
    return out


def giveaway_stats(conn, gid):
    p = conn.execute("SELECT COUNT(*) AS c FROM participants WHERE giveaway_id=?",
                     (gid,)).fetchone()
    r = conn.execute("SELECT COUNT(*) AS c, AVG(stars) AS a FROM ratings "
                     "WHERE giveaway_id=? AND stars BETWEEN 1 AND 5", (gid,)).fetchone()
    cnt = to_int(safe(p, "c"), 0)
    rcnt = to_int(safe(r, "c"), 0)
    avg = safe(r, "a")
    return {"participants": cnt, "ratings": rcnt,
            "avg": (round(avg, 1) if avg is not None else "—")}


def finish_giveaway(conn, gid):
    row = conn.execute("SELECT * FROM giveaways WHERE id=?", (gid,)).fetchone()
    if row is None or safe(row, "finished"):
        return
    parts = conn.execute("SELECT id FROM participants WHERE giveaway_id=?",
                         (gid,)).fetchall()
    ids = [safe(p, "id") for p in parts if safe(p, "id") is not None]
    if ids:
        k = max(1, min(to_int(safe(row, "prize_count"), 1), len(ids)))
        chosen = random.SystemRandom().sample(ids, k)
        for place, pid in enumerate(chosen, start=1):
            conn.execute("INSERT INTO winners (giveaway_id, participant_id, place) "
                         "VALUES (?,?,?)", (gid, pid, place))
    conn.execute("UPDATE giveaways SET finished=1, finished_at=? WHERE id=?",
                 (datetime.now().isoformat(timespec="seconds"), gid))


@app.before_request
def assign_device():
    g.device = request.cookies.get("rzgrsh_dev") or secrets.token_hex(16)


@app.before_request
def load_session_user():
    g.user = None
    if request.path.startswith("/static") or request.path.startswith("/img"):
        return
    uid = parse_session(request.cookies.get("rzgrsh_sess"))
    if uid is None:
        return
    conn = get_db()
    row = conn.execute("SELECT id, name FROM users WHERE id=?", (uid,)).fetchone()
    if row is None:
        return
    g.user = dict(row)
    # розыгрыши, созданные до появления аккаунтов, привязываем к аккаунту,
    # если они были созданы с этого устройства
    try:
        conn.execute("UPDATE giveaways SET owner_user_id=? "
                     "WHERE owner_device=? AND owner_user_id IS NULL",
                     (g.user["id"], g.device))
        conn.commit()
    except Exception:
        pass


@app.before_request
def auto_finish_by_time():
    if request.path.startswith("/static") or request.path.startswith("/img"):
        return
    try:
        conn = get_db()
        rows = conn.execute("SELECT id, end_time FROM giveaways "
                            "WHERE finished=0").fetchall()
        now = datetime.now()
        changed = False
        for r in rows:
            d = parse_dt(safe(r, "end_time"))
            if d is not None and d <= now:
                finish_giveaway(conn, safe(r, "id"))
                changed = True
        if changed:
            conn.commit()
    except Exception:
        pass


@app.after_request
def persist_device(resp):
    resp.set_cookie("rzgrsh_dev", g.get("device", secrets.token_hex(16)),
                    max_age=60 * 60 * 24 * 365 * 5, samesite="Lax")
    return resp


# ----------------------------------------------------------------------------
# CSS
# ----------------------------------------------------------------------------

CSS = """
:root{--bg:#050506;--card:#0d0d10;--card2:#131318;--border:#232329;
--red:#ff2b2b;--red-dim:#8f1616;--green:#2ecc71;--text:#f2f2f4;--muted:#8d8d97;
--mono:'JetBrains Mono','Fira Code',ui-monospace,Consolas,monospace}
*{box-sizing:border-box;margin:0;padding:0}
html{-webkit-text-size-adjust:100%}
body{background:var(--bg);color:var(--text);min-height:100vh;display:flex;
flex-direction:column;font-family:'Segoe UI',system-ui,-apple-system,Roboto,sans-serif;
line-height:1.5;overflow-x:hidden}
a{color:var(--red);text-decoration:none;transition:color .15s}
a:hover{color:#ff5c5c}
.topbar{position:sticky;top:0;z-index:20;display:flex;align-items:center;gap:12px;
padding:12px 16px;border-bottom:1px solid var(--border);flex-wrap:wrap;
background:rgba(5,5,6,.92);backdrop-filter:blur(8px)}
.brand{font-family:var(--mono);font-weight:700;font-size:24px;letter-spacing:3px;color:var(--text)}
.brand .cursor{color:var(--red);animation:blink 1.1s steps(2,start) infinite}
@keyframes blink{50%{opacity:0}}
.tagline{color:var(--muted);font-size:13px}
.spacer{flex:1}
.user-line{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.wrap{flex:1;width:100%;max-width:1080px;margin:0 auto;padding:18px 14px 40px}
.foot{border-top:1px solid var(--border);padding:14px;color:var(--muted);
font-size:12px;text-align:center;font-family:var(--mono)}
.flash{max-width:1080px;margin:12px auto -6px;padding:11px 14px;border-left:3px solid var(--border);
background:var(--card);border-radius:0 8px 8px 0;font-size:14px;animation:slide .25s ease}
@keyframes slide{from{opacity:0;transform:translateY(-6px)}to{opacity:1;transform:none}}
.flash-err{border-left-color:var(--red);color:#ffb3b3}
.flash-ok{border-left-color:var(--green);color:#b8f0cd}
h1{font-size:22px;margin:6px 0 16px;font-family:var(--mono);letter-spacing:1px}
h2{font-size:16px;margin:24px 0 10px}
h2::before{content:'// ';color:var(--red);font-family:var(--mono)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(270px,1fr));gap:16px}
.card{background:var(--card);border:1px solid var(--border);border-radius:12px;
overflow:hidden;transition:border-color .15s,transform .15s;position:relative}
.card:hover{border-color:var(--red-dim);transform:translateY(-2px)}
.card-img{width:100%;height:150px;object-fit:contain;display:block;background:var(--card2);cursor:zoom-in}
.noimg{width:100%;height:150px;display:flex;align-items:center;justify-content:center;
color:#333;background:repeating-linear-gradient(45deg,#0d0d10,#0d0d10 10px,#101014 10px,#101014 20px);
font-family:var(--mono);font-size:12px;letter-spacing:2px}
.img-expand{position:absolute;top:8px;right:8px;z-index:3;width:34px;height:34px;
border:1px solid rgba(35,35,41,.9);border-radius:8px;background:rgba(13,13,16,.75);
color:var(--text);font-size:18px;line-height:1;cursor:pointer;padding:0;
display:flex;align-items:center;justify-content:center;transition:background .15s,border-color .15s}
.img-expand:hover{background:var(--red-dim);border-color:var(--red)}
#lb{position:fixed;inset:0;background:rgba(0,0,0,.93);z-index:100;display:none;
align-items:center;justify-content:center;padding:16px}
#lb.open{display:flex}
#lb img{max-width:100%;max-height:100%;object-fit:contain}
#lb-close{position:absolute;top:10px;right:10px;width:44px;height:44px;border:none;
border-radius:10px;background:var(--card2);color:var(--text);font-size:22px;cursor:pointer}
#lb-close:hover{background:var(--red-dim)}
.card-body{padding:14px}
.card-title{font-size:17px;font-weight:600}
.card-desc{color:var(--muted);font-size:13px;margin:6px 0 10px;white-space:pre-line;word-break:break-word}
.stats{display:flex;gap:10px;flex-wrap:wrap;margin:10px 0}
.stat{background:var(--card2);border:1px solid var(--border);border-radius:8px;
padding:6px 10px;font-size:11px;color:var(--muted)}
.stat b{color:var(--red);font-family:var(--mono);font-size:15px;display:block}
.stat-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(130px,1fr));gap:10px}
.stat-grid .stat{padding:14px 10px;text-align:center}
.stat-grid .stat b{font-size:24px}
.badge{display:inline-block;font-family:var(--mono);font-size:11px;letter-spacing:1px;
padding:3px 8px;border-radius:4px;border:1px solid var(--border);color:var(--muted);white-space:nowrap}
.badge-on{border-color:var(--red);color:var(--red)}
.btn{display:inline-block;border:none;border-radius:8px;padding:10px 16px;font-size:14px;
font-weight:600;cursor:pointer;font-family:inherit;text-align:center;transition:background .15s,opacity .15s}
.btn:active{transform:translateY(1px)}
.btn[disabled]{opacity:.6;cursor:wait}
.btn-primary{background:linear-gradient(135deg,#ff2b2b,#d61a1a);color:#fff}
.btn-primary:hover{background:linear-gradient(135deg,#ff4444,#e11e1e)}
.btn-ghost{background:transparent;border:1px solid var(--border);color:var(--text)}
.btn-ghost:hover{border-color:var(--red);color:var(--red)}
.btn-danger{background:transparent;border:1px solid var(--red-dim);color:var(--red)}
.btn-danger:hover{background:var(--red-dim)}
.btn-sm{padding:6px 12px;font-size:12px;border-radius:6px}
.btn-block{display:block;width:100%}
.btn-inline{width:auto}
label{display:block;font-size:12px;color:var(--muted);margin:12px 0 5px;
text-transform:uppercase;letter-spacing:.6px;font-family:var(--mono)}
label .plain{text-transform:none;letter-spacing:0;font-size:12px}
input[type=text],input[type=number],input[type=password],input[type=datetime-local],textarea{
width:100%;background:#08080a;border:1px solid var(--border);border-radius:8px;
color:var(--text);padding:11px 12px;font-size:15px;font-family:inherit;transition:border-color .15s}
input:focus,textarea:focus{outline:none;border-color:var(--red)}
textarea{min-height:90px;resize:vertical}
input[type=datetime-local]{color-scheme:dark}
input[type=file]{color:var(--muted);font-size:13px}
.hint{font-size:12px;color:var(--red);margin-top:6px}
.mut{color:var(--muted);font-size:13px}
.row{display:flex;gap:10px;flex-wrap:wrap;align-items:center}
.spread{display:flex;justify-content:space-between;gap:10px;flex-wrap:wrap;align-items:center}
.form-card{background:var(--card);border:1px solid var(--border);border-radius:12px;
padding:18px;margin-top:16px}
.auth-card{max-width:420px;margin:24px auto 0}
.create-box{background:var(--card);border:1px solid var(--border);border-radius:12px;
margin-bottom:24px;overflow:hidden}
.create-box summary{cursor:pointer;padding:14px 16px;font-weight:600;color:var(--red);
font-family:var(--mono);letter-spacing:.5px;user-select:none;list-style:none;transition:background .15s}
.create-box summary:hover{background:var(--card2)}
.create-box summary::-webkit-details-marker{display:none}
.create-box summary::before{content:'+';color:var(--muted);margin-right:10px}
.create-box[open] summary::before{content:'−'}
.create-box form{padding:2px 16px 16px}
.link-box{display:flex;gap:8px;flex-wrap:wrap}
.link-box input{flex:1;min-width:180px;font-family:var(--mono);font-size:13px}
.list{list-style:none}
.list li{display:flex;justify-content:space-between;gap:10px;align-items:center;
padding:10px 4px;border-bottom:1px solid var(--border);flex-wrap:wrap}
.winners{list-style:none;counter-reset:w}
.winners li{padding:10px 12px;background:var(--card2);border:1px solid var(--red-dim);
border-radius:8px;margin-bottom:8px;font-weight:600}
.winners li::before{counter-increment:w;content:counter(w) '. ';color:var(--red);font-family:var(--mono)}
.review{border:1px solid var(--border);border-left:3px solid var(--red);border-radius:8px;
padding:10px 12px;margin-bottom:10px;background:var(--card2)}
.review .stars-view{color:var(--red);font-size:16px;letter-spacing:2px;white-space:nowrap}
.review .who{font-size:12px;color:var(--muted);font-family:var(--mono)}
.notice{border:1px solid var(--red);border-radius:10px;padding:12px 14px;margin:14px 0;font-size:14px}
.notice-gray{border-color:var(--border)}
.notice-win{border-color:var(--green);color:#b8f0cd;font-weight:600}
.big-star-label{font-weight:600;margin:4px 0 10px}
.stars{display:inline-flex;flex-direction:row-reverse;gap:4px;position:relative}
.stars input{position:absolute;opacity:0;pointer-events:none}
.stars label{font-size:34px;line-height:1;color:#3c3c44;cursor:pointer;margin:0;transition:color .1s}
.stars label:hover,.stars label:hover ~ label{color:#6b6b75}
.stars input:checked ~ label{color:var(--red)}
.bar-row{display:flex;align-items:center;gap:10px;margin:7px 0}
.bar-label{width:42px;color:var(--muted);font-size:12px;font-family:var(--mono);flex-shrink:0}
.bar{flex:1;height:10px;background:var(--card2);border-radius:5px;overflow:hidden;border:1px solid var(--border)}
.bar-fill{height:100%;background:var(--red);border-radius:5px;min-width:2px;transition:width .3s}
.bar-num{width:40px;text-align:right;font-family:var(--mono);font-size:12px;color:var(--muted)}
.ptable{width:100%;border-collapse:collapse;background:var(--card);
border:1px solid var(--border);border-radius:12px;overflow:hidden;font-size:14px}
.ptable th{background:var(--card2);text-align:left;padding:10px 12px;
color:var(--muted);font-family:var(--mono);font-size:11px;letter-spacing:.6px;
text-transform:uppercase;border-bottom:1px solid var(--border)}
.ptable td{padding:10px 12px;border-bottom:1px solid var(--border);vertical-align:top}
.ptable tr:last-child td{border-bottom:none}
.ptable .mono{font-family:var(--mono);color:var(--muted)}
.ptable .review-cell{max-width:260px;word-break:break-word}
.ptable .row-winner{background:rgba(255,43,43,.07)}
.table-scroll{overflow-x:auto;-webkit-overflow-scrolling:touch}
@media(max-width:640px){
 .topbar{padding:12px;gap:10px}
 .brand{font-size:20px}
 .tagline{font-size:11px}
 h1{font-size:19px}
 h2{font-size:15px}
 .wrap{padding:14px 10px 32px}
 .grid{grid-template-columns:1fr}
 .btn{width:100%;margin-top:6px}
 .btn-inline{width:auto;margin-top:0}
 .topbar .btn{margin-top:0}
 .stars label{font-size:42px}
 .card-img{height:130px}
 .stat-grid{grid-template-columns:1fr 1fr}
 .link-box{flex-direction:column;align-items:stretch}
 .link-box input{min-width:0;width:100%}
 .ptable{min-width:620px}
 .bar-num{width:34px}
 .img-expand{width:40px;height:40px}
}
"""

# ----------------------------------------------------------------------------
# Шаблоны
# ----------------------------------------------------------------------------

T_BASE = """<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#050506">
<title>{% if page_title %}{{ page_title }} — {% endif %}RZGRSH</title>
<style>{{ css|safe }}</style>
</head>
<body>
<header class="topbar">
  <a class="brand" href="{{ url_for('index') }}">RZGRSH<span class="cursor">_</span></a>
  <span class="tagline">рандомайзер розыгрышей</span>
  <span class="spacer"></span>
  <span class="user-line">
    {% if g.user %}
      <span class="tagline">вы вошли как <b>{{ g.user['name'] }}</b></span>
      <form method="post" action="{{ url_for('logout') }}" style="display:inline;margin:0">
        <button class="btn btn-danger btn-sm btn-inline" type="submit"
                title="Завершить сессию на этом устройстве">Выйти</button>
      </form>
      <form method="post" action="{{ url_for('delete_account') }}" style="display:inline;margin:0"
            onsubmit="return confirm('Удалить аккаунт вместе со всеми розыгрышами, участниками и отзывами? Действие необратимо.')">
        <button class="btn btn-danger btn-sm btn-inline" type="submit"
                title="Удалить аккаунт безвозвратно">Удалить аккаунт</button>
      </form>
    {% else %}
      <a class="btn btn-ghost btn-sm btn-inline" href="{{ url_for('login_page') }}">Войти</a>
    {% endif %}
  </span>
</header>
{% with msgs = get_flashed_messages(with_categories=true) %}
  {% for cat, m in msgs %}<div class="flash flash-{{ cat }}">{{ m }}</div>{% endfor %}
{% endwith %}
<main class="wrap">
{{ content|safe }}
</main>
<footer class="foot">RZGRSH — розыгрыши без регистрации</footer>

<div id="lb" aria-hidden="true">
  <img id="lb-img" alt="">
  <button id="lb-close" type="button" title="Закрыть">✕</button>
</div>

<script>
(function(){
  var lb = document.getElementById('lb');
  var lbImg = document.getElementById('lb-img');
  function openLB(src){
    lbImg.src = src;
    lb.classList.add('open');
  }
  function closeLB(){
    lb.classList.remove('open');
    lbImg.src = '';
  }
  lb.addEventListener('click', function(e){
    if(e.target === lb || e.target === lbImg){ closeLB(); }
  });
  document.getElementById('lb-close').addEventListener('click', closeLB);
  document.addEventListener('keydown', function(e){
    if(e.key === 'Escape'){ closeLB(); }
  });

  document.querySelectorAll('.card-img').forEach(function(img){
    var card = img.closest('.card');
    if(!card || card.querySelector('.img-expand')) return;
    var b = document.createElement('button');
    b.className = 'img-expand';
    b.type = 'button';
    b.title = 'На весь экран';
    b.textContent = '⛶';
    b.addEventListener('click', function(ev){
      ev.stopPropagation();
      openLB(img.src);
    });
    card.appendChild(b);
    img.addEventListener('click', function(){ openLB(img.src); });
  });
})();

document.addEventListener('submit', function(e){
  var b = e.target.querySelector('button[type=submit]');
  if(b){ setTimeout(function(){ b.disabled = true; b.textContent = 'Обрабатываем…'; }, 0); }
});
</script>
</body>
</html>"""

T_AUTH = """
<h1>{{ 'Создать аккаунт' if mode == 'create' else 'Вход' }}</h1>
<div class="form-card auth-card">
<form method="post" action="{{ url_for('login_submit') }}">
  <input type="hidden" name="mode" value="{{ mode }}">
  <input type="hidden" name="next" value="{{ next_url }}">
  <label>Имя (логин)</label>
  <input type="text" name="username" maxlength="40" minlength="2" required
         autocomplete="username" placeholder="Например: Иван">
  <label>Пароль <span class="plain">— {% if mode == 'create' %}необязательно{% else %}если не задан, оставьте пустым{% endif %}</span></label>
  <input type="password" name="password" autocomplete="current-password">
  {% if mode == 'create' %}
  <p class="hint">Если не задать пароль, войти в этот аккаунт сможет любой, кто знает имя. Рекомендуем придумать пароль.</p>
  {% endif %}
  <button class="btn btn-primary btn-block" type="submit">
    {{ 'Создать аккаунт' if mode == 'create' else 'Войти' }}
  </button>
</form>
<p class="mut" style="margin-top:14px;text-align:center">
  {% if mode == 'create' %}
    Уже есть аккаунт? <a href="{{ url_for('login_page') }}">Войти</a>
  {% else %}
    Нет аккаунта? <a href="{{ url_for('login_page', mode='create') }}">Создать аккаунт</a>
  {% endif %}
</p>
</div>
"""

T_INDEX = """
<h1>Панель организатора</h1>
<details class="create-box"{% if open_create %} open{% endif %}>
<summary>Создать розыгрыш</summary>
<form method="post" action="{{ url_for('create') }}" enctype="multipart/form-data">
  <label>Картинка (сверху карточки)</label>
  <input type="file" name="image" accept="image/*">
  <label>Название розыгрыша</label>
  <input type="text" name="title" maxlength="120" required placeholder="Например: Розыгрыш наушников">
  <label>Описание</label>
  <textarea name="description" maxlength="2000" placeholder="Условия, сроки выдачи приза и т.д."></textarea>
  <label>Приз</label>
  <input type="text" name="prize" maxlength="200" required placeholder="Что разыгрывается">
  <label>Количество призовых мест (победителей)</label>
  <input type="number" name="prize_count" min="1" max="500" value="1" required>
  <label>Дата и время завершения</label>
  <input type="datetime-local" name="end_time" required>
  <label>Текст на кнопке участия</label>
  <input type="text" name="button_text" maxlength="40" value="Участвовать">
  <p class="hint">После создания откроется страница управления — там кнопка «Скопировать ссылку».</p>
  <button class="btn btn-primary btn-block" type="submit">Создать розыгрыш</button>
</form>
</details>

<h2>Розыгрыши</h2>
{% if not items %}
<p class="mut">Пока пусто. Создайте первый розыгрыш — участвовать в нём можно будет только по личной ссылке.</p>
{% endif %}
<div class="grid">
{% for r in items %}
  <article class="card">
    {% if r.get('image') %}<img class="card-img" src="{{ url_for('img', name=r['image']) }}" alt="" loading="lazy">{% else %}<div class="noimg">RZGRSH</div>{% endif %}
    <div class="card-body">
      <div class="spread">
        <span class="card-title">{{ r.get('title') or 'Без названия' }}</span>
        <span class="badge {{ 'badge-on' if not r.get('finished') else '' }}">{{ 'АКТИВЕН' if not r.get('finished') else 'ЗАВЕРШЁН' }}</span>
      </div>
      <div class="stats">
        <span class="stat"><b>{{ r.get('participants', 0) }}</b>участников</span>
        <span class="stat"><b>{{ r.get('ratings', 0) }}</b>оценок</span>
        <span class="stat"><b>{{ r.get('avg', '—') }}</b>средний балл</span>
      </div>
      <div class="mut">Завершение: {{ r.get('end_time')|dt }}</div>
      <div class="row" style="margin-top:12px">
        <a class="btn btn-ghost btn-sm btn-inline" href="{{ url_for('view', gid=r['id']) }}">Просмотр</a>
        <a class="btn btn-primary btn-sm btn-inline" href="{{ url_for('manage', admin_token=r['admin_token']) }}">Управление</a>
      </div>
    </div>
  </article>
{% endfor %}
</div>
"""

CARD_BLOCK = """
<article class="card" style="margin-top:12px">
  {% if r.get('image') %}<img class="card-img" src="{{ url_for('img', name=r['image']) }}" alt="">{% else %}<div class="noimg">RZGRSH</div>{% endif %}
  <div class="card-body">
    <div class="spread">
      <span class="card-title">{{ r.get('title') or 'Без названия' }}</span>
      <span class="badge {{ 'badge-on' if not r.get('finished') else '' }}">{{ 'АКТИВЕН' if not r.get('finished') else 'ЗАВЕРШЁН' }}</span>
    </div>
    {% if r.get('description') %}<div class="card-desc">{{ r['description'] }}</div>{% endif %}
    <div class="stats">
      <span class="stat"><b>{{ r.get('prize_count', 1) }}</b>призовых мест</span>
      <span class="stat"><b>{{ stats.get('participants', 0) }}</b>участников</span>
    </div>
    <div class="mut">Приз: {{ r.get('prize') or '—' }}</div>
    <div class="mut">Завершение: {{ r.get('end_time')|dt }}</div>
  </div>
</article>
"""

PARTICIPANTS_BLOCK = """
<h2>Участники</h2>
{% if participants %}
<ul class="list">
{% for p in participants %}
  <li>
    <span><b>{{ p.get('name') or 'Аноним' }}</b></span>
    <span class="mut">{{ p.get('joined_at')|dt }}</span>
  </li>
{% endfor %}
</ul>
{% else %}
<p class="mut">Пока никто не присоединился.</p>
{% endif %}
"""

REVIEWS_BLOCK = """
<h2>Отзывы</h2>
{% if reviews %}
  {% for rv in reviews %}
  <div class="review">
    <div class="spread">
      <b>{{ rv.get('name') or 'Аноним' }}</b>
      <span class="stars-view">{{ rv.get('stars_str') }}</span>
    </div>
    {% if rv.get('review') %}<p style="margin-top:6px">{{ rv['review'] }}</p>{% endif %}
    <div class="who">{{ rv.get('created_at')|dt }}</div>
  </div>
  {% endfor %}
{% else %}
<p class="mut">Оценок пока нет.</p>
{% endif %}
"""

T_GIVEAWAY = """
<a class="mut" href="{{ url_for('index') }}">← на главную</a>
""" + CARD_BLOCK + """
{% if not r.get('finished') and end_ts %}
<div class="notice notice-gray">До завершения розыгрыша: <b id="cdv">…</b></div>
{% endif %}
{% if banned %}
<div class="notice">Организатор удалил вас из этого розыгрыша. Повторное участие недоступно.</div>
{% elif joined %}
<div class="notice notice-gray">Вы участвуете в розыгрыше «{{ r.get('title') }}»</div>
{% elif r.get('finished') %}
<div class="notice notice-gray">Розыгрыш завершён.</div>
{% elif is_owner %}
<div class="notice notice-gray">Это ваш розыгрыш — организатор в нём не участвует. Ссылку для участников копируйте на странице управления.</div>
{% else %}
<div class="form-card">
  <h2>Участие</h2>
  <div class="notice" style="font-weight:600">Укажите своё настоящее имя, иначе результат засчитан не будет. Повторяющиеся имена в одном розыгрыше не допускаются.</div>
  <form method="post" action="{{ url_for('join', token=r.get('token')) }}">
    <label>Ваше имя</label>
    <input type="text" name="name" maxlength="80" minlength="2" required
           pattern="[А-Яа-яЁёA-Za-z\\- ]+"
           title="Имя может содержать только буквы, пробел и дефис"
           autocomplete="name" placeholder="Например: Иван"
           value="{{ (g.user['name'] if g.user) or '' }}">
    <button class="btn btn-primary btn-block" type="submit">{{ r.get('button_text') or 'Участвовать' }}</button>
  </form>
</div>
{% endif %}

{% if r.get('finished') %}
  {% if is_winner %}
  <div class="notice notice-win">Поздравляем — вы победили в этом розыгрыше!</div>
  {% elif joined %}
  <div class="notice notice-gray">Вы участвовали, но не победили. Спасибо за участие!</div>
  {% endif %}
  {% if winners %}
  <h2>Победители</h2>
  <ol class="winners">{% for w in winners %}<li>{{ w.get('name') or 'Аноним' }}</li>{% endfor %}</ol>
  {% else %}
  <h2>Победители</h2>
  <p class="mut">Победители не определены — участников не было.</p>
  {% endif %}
{% endif %}

<h2>Оценка</h2>
{% if joined %}
<p class="big-star-label">Хотите ли вы его оценить?</p>
<form method="post" action="{{ url_for('rate', token=r.get('token')) }}">
  <div class="stars">
  {% for v in [5,4,3,2,1] %}
    <input type="radio" id="st{{ v }}" name="stars" value="{{ v }}" required
      {% if rating and rating.get('stars') == v %}checked{% endif %}>
    <label for="st{{ v }}" title="{{ v }}">★</label>
  {% endfor %}
  </div>
  <label>Текстовый отзыв (необязательно)</label>
  <textarea name="review" maxlength="1000" placeholder="Что понравилось, что нет…">{{ (rating.get('review') or '') if rating else '' }}</textarea>
  <button class="btn btn-primary btn-block" type="submit">{{ 'Обновить оценку' if rating else 'Отправить оценку' }}</button>
</form>
{% else %}
<p class="mut">Оценить розыгрыш могут только участники — после вступления. Оценку можно оставить и после завершения розыгрыша.</p>
{% endif %}

""" + PARTICIPANTS_BLOCK + REVIEWS_BLOCK + """
{% if not r.get('finished') and end_ts %}
<script>
(function(){
  var end = {{ end_ts }};
  var el = document.getElementById('cdv');
  if(!el) return;
  function pad(n){ return (n < 10 ? '0' : '') + n; }
  function tick(){
    var s = Math.floor((end - Date.now()) / 1000);
    if(s <= 0){ el.textContent = 'завершается…'; return; }
    var d = Math.floor(s / 86400), h = Math.floor(s % 86400 / 3600),
        m = Math.floor(s % 3600 / 60), sec = s % 60;
    el.textContent = (d ? d + ' дн. ' : '') + pad(h) + ':' + pad(m) + ':' + pad(sec);
    setTimeout(tick, 1000);
  }
  tick();
})();
</script>
{% endif %}
"""

T_VIEW = """
<a class="mut" href="{{ url_for('index') }}">← на главную</a>
""" + CARD_BLOCK + """
<div class="stats" style="margin-top:14px">
  <span class="stat"><b>{{ stats.get('participants', 0) }}</b>участников</span>
  <span class="stat"><b>{{ stats.get('ratings', 0) }}</b>оценок</span>
  <span class="stat"><b>{{ stats.get('avg', '—') }}</b>средний балл</span>
</div>
<p class="mut">Участие в этом розыгрыше возможно только по личной ссылке от организатора.</p>

{% if r.get('finished') %}
  {% if winners %}
  <h2>Победители</h2>
  <ol class="winners">{% for w in winners %}<li>{{ w.get('name') or 'Аноним' }}</li>{% endfor %}</ol>
  {% else %}
  <h2>Победители</h2>
  <p class="mut">Победители не определены — участников не было.</p>
  {% endif %}
{% else %}
<p class="mut" style="margin-top:14px">Розыгрыш ещё идёт — победители появятся после завершения.</p>
{% endif %}

""" + PARTICIPANTS_BLOCK + REVIEWS_BLOCK

T_MANAGE = """
<a class="mut" href="{{ url_for('index') }}">← панель организатора</a>
<h1>Управление: {{ r.get('title') or 'Без названия' }}</h1>
<div class="form-card">
  <h2>Ссылка для участников</h2>
  <div class="link-box">
    <input type="text" id="plink" value="{{ p_link }}" readonly>
    <button class="btn btn-primary btn-inline" type="button" onclick="copyTo('plink')">Скопировать ссылку</button>
  </div>
  <p class="mut" style="margin-top:8px">Участники попадают в розыгрыш только по этой ссылке. С главной сайта участвовать нельзя.</p>
  <p class="mut" style="margin-top:4px">Организатор не может участвовать в собственном розыгрыше — браузер этого устройства распознаётся и не пускает в игру.</p>
</div>

<h2>Статистика</h2>
<div class="stat-grid">
  <span class="stat"><b>{{ stats.get('participants', 0) }}</b>участников</span>
  <span class="stat"><b>{{ stats.get('ratings', 0) }}</b>оценок</span>
  <span class="stat"><b>{{ stats.get('avg', '—') }}</b>средний балл</span>
  <span class="stat"><b>{{ 'да' if r.get('finished') else 'нет' }}</b>завершён</span>
</div>

<h2>Распределение оценок</h2>
{% if stars_bars %}
  {% for b in stars_bars %}
  <div class="bar-row">
    <span class="bar-label">{{ b.label }}</span>
    <div class="bar"><div class="bar-fill" style="width: {{ b.pct }}%"></div></div>
    <span class="bar-num">{{ b.cnt }}</span>
  </div>
  {% endfor %}
{% else %}
<p class="mut">Оценок пока нет.</p>
{% endif %}

<h2>Участники за последние 7 дней</h2>
{% if daily_bars %}
  {% for b in daily_bars %}
  <div class="bar-row">
    <span class="bar-label">{{ b.label }}</span>
    <div class="bar"><div class="bar-fill" style="width: {{ b.pct }}%"></div></div>
    <span class="bar-num">{{ b.cnt }}</span>
  </div>
  {% endfor %}
{% endif %}

<h2>Список участников</h2>
{% if participants %}
<div class="table-scroll">
<table class="ptable">
<thead>
<tr><th>№</th><th>Имя</th><th>Вошёл</th><th>Оценка</th><th>Отзыв</th><th></th></tr>
</thead>
<tbody>
{% for p in participants %}
  <tr class="{{ 'row-winner' if p.get('won') else '' }}">
    <td class="mono">{{ p.get('num') }}</td>
    <td><b>{{ p.get('name') or 'Аноним' }}</b>
        {% if p.get('won') %}<span class="badge badge-on">ПОБЕДИТЕЛЬ</span>{% endif %}</td>
    <td class="mut">{{ p.get('joined_at')|dt }}</td>
    <td class="stars-view" style="color:var(--red)">{{ p.get('stars_str') }}</td>
    <td class="mut review-cell">{{ p.get('review') or '—' }}</td>
    <td>
      <form method="post" action="{{ url_for('remove', admin_token=r.get('admin_token'), pid=p['id']) }}"
            onsubmit="return confirm('Удалить участника? Он не сможет перезайти в этот розыгрыш.')">
        <button class="btn btn-danger btn-sm btn-inline" type="submit">Удалить</button>
      </form>
    </td>
  </tr>
{% endfor %}
</tbody>
</table>
</div>
<a class="btn btn-ghost btn-sm" style="margin-top:12px" href="{{ url_for('export', admin_token=r.get('admin_token')) }}">Скачать список (CSV)</a>
{% else %}
<p class="mut">Пока никто не присоединился.</p>
{% endif %}

{% if winners %}
<h2>Победители</h2>
<ol class="winners">{% for w in winners %}<li>{{ w.get('name') or 'Аноним' }}</li>{% endfor %}</ol>
{% endif %}

<h2>Действия</h2>
<div class="row">
  <a class="btn btn-ghost btn-inline" href="{{ url_for('edit', admin_token=r.get('admin_token')) }}">Редактировать</a>
  {% if not r.get('finished') %}
  <form method="post" action="{{ url_for('finish', admin_token=r.get('admin_token')) }}"
        onsubmit="return confirm('Завершить розыгрыш досрочно и выбрать победителей?')">
    <button class="btn btn-primary btn-inline" type="submit">Завершить досрочно</button>
  </form>
  {% endif %}
  <form method="post" action="{{ url_for('delete', admin_token=r.get('admin_token')) }}"
        onsubmit="return confirm('Удалить розыгрыш безвозвратно?')">
    <button class="btn btn-danger btn-inline" type="submit">Удалить розыгрыш</button>
  </form>
</div>

<script>
function copyTo(id){
  var el = document.getElementById(id);
  el.select();
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(el.value).then(function(){
      alert('Ссылка скопирована');
    }, function(){ fallbackCopy(el); });
  } else { fallbackCopy(el); }
}
function fallbackCopy(el){
  try { document.execCommand('copy'); alert('Ссылка скопирована'); }
  catch(e){ alert('Скопируйте ссылку вручную'); }
}
</script>
"""

T_EDIT = """
<a class="mut" href="{{ url_for('manage', admin_token=r.get('admin_token')) }}">← к управлению</a>
<h1>Редактирование розыгрыша</h1>
{% if r.get('finished') %}
<p class="mut">Розыгрыш уже завершён — победители не пересчитываются.</p>
{% endif %}
<div class="form-card">
<form method="post" enctype="multipart/form-data">
  <label>Картинка (оставьте пустым, чтобы не менять)</label>
  <input type="file" name="image" accept="image/*">
  {% if r.get('image') %}<p class="mut">Сейчас: {{ r['image'] }}</p>{% endif %}
  <label>Название розыгрыша</label>
  <input type="text" name="title" maxlength="120" required value="{{ r.get('title') or '' }}">
  <label>Описание</label>
  <textarea name="description" maxlength="2000">{{ r.get('description') or '' }}</textarea>
  <label>Приз</label>
  <input type="text" name="prize" maxlength="200" required value="{{ r.get('prize') or '' }}">
  <label>Количество призовых мест</label>
  <input type="number" name="prize_count" min="1" max="500" required value="{{ r.get('prize_count', 1) }}">
  <label>Дата и время завершения</label>
  <input type="datetime-local" name="end_time" required value="{{ end_value }}">
  <label>Текст на кнопке участия</label>
  <input type="text" name="button_text" maxlength="40" value="{{ r.get('button_text') or 'Участвовать' }}">
  <button class="btn btn-primary btn-block" type="submit">Сохранить</button>
</form>
</div>
"""

T_404 = """
<h1>404</h1>
<p class="mut">Такой страницы или розыгрыша не существует. <a href="{{ url_for('index') }}">На главную</a></p>
"""


def page(body_template, page_title="", **ctx):
    body = render_template_string(body_template, **ctx)
    return render_template_string(T_BASE, content=body, css=CSS, page_title=page_title)


# ----------------------------------------------------------------------------
# Маршруты
# ----------------------------------------------------------------------------

def require_login_redirect():
    if not g.user:
        return redirect(url_for("login_page"))
    return None


@app.route("/login")
def login_page():
    if g.user:
        return redirect(url_for("index"))
    mode = request.args.get("mode", "login")
    if mode not in ("login", "create"):
        mode = "login"
    next_url = request.args.get("next", "")
    if not next_url.startswith("/") or next_url.startswith("//"):
        next_url = ""
    return page(T_AUTH, "Вход" if mode == "login" else "Создать аккаунт",
                mode=mode, next_url=next_url)


@app.route("/login", methods=["POST"])
def login_submit():
    mode = request.form.get("mode", "login")
    username = request.form.get("username", "").strip()
    password = request.form.get("password", "")
    next_url = request.form.get("next", "")
    if not next_url.startswith("/") or next_url.startswith("//"):
        next_url = ""
    back = url_for("login_page", mode=mode if mode == "create" else None)

    if not LOGIN_RE.match(username):
        flash("Имя может содержать только буквы, цифры, пробел, дефис и подчёркивание (2–40 символов)", "err")
        return redirect(back)
    if forbid_text(username):
        flash("Это имя не подходит: содержит запрещённое слово. Выберите другое", "err")
        return redirect(back)

    conn = get_db()
    if mode == "create":
        if conn.execute("SELECT 1 FROM users WHERE name_lower=?",
                        (username.lower(),)).fetchone():
            flash("Это имя уже занято — придумайте другое или войдите в него", "err")
            return redirect(back)
        if password:
            if len(password) < 4:
                flash("Пароль должен быть не короче 4 символов — или оставьте поле пустым", "err")
                return redirect(back)
            ph = hash_password(password)
        else:
            ph = ""
        cur = conn.execute(
            "INSERT INTO users (name, name_lower, pass_hash, created_at) VALUES (?,?,?,?)",
            (username, username.lower(), ph,
             datetime.now().isoformat(timespec="seconds")))
        conn.commit()
        uid = cur.lastrowid
        try:
            conn.execute("UPDATE giveaways SET owner_user_id=? "
                         "WHERE owner_device=? AND owner_user_id IS NULL",
                         (uid, g.device))
            conn.commit()
        except Exception:
            pass
        resp = redirect(next_url or url_for("index"))
        resp.set_cookie("rzgrsh_sess", sign_session(uid),
                        max_age=60 * 60 * 24 * 30, samesite="Lax")
        flash("Аккаунт создан. Добро пожаловать!", "ok")
        return resp

    row = conn.execute("SELECT * FROM users WHERE name_lower=?",
                       (username.lower(),)).fetchone()
    if row is None:
        flash("Ошибка входа: неверное имя или пароль", "err")
        return redirect(back)
    ph = safe(row, "pass_hash") or ""
    if ph and not check_password(password, ph):
        flash("Ошибка входа: неверное имя или пароль", "err")
        return redirect(back)
    uid = safe(row, "id")
    try:
        conn.execute("UPDATE giveaways SET owner_user_id=? "
                     "WHERE owner_device=? AND owner_user_id IS NULL",
                     (uid, g.device))
        conn.commit()
    except Exception:
        pass
    resp = redirect(next_url or url_for("index"))
    resp.set_cookie("rzgrsh_sess", sign_session(uid),
                    max_age=60 * 60 * 24 * 30, samesite="Lax")
    return resp


@app.route("/logout", methods=["POST"])
def logout():
    resp = redirect(url_for("login_page"))
    resp.delete_cookie("rzgrsh_sess")
    flash("Вы вышли из аккаунта", "ok")
    return resp


@app.route("/account/delete", methods=["POST"])
def delete_account():
    if not g.user:
        return redirect(url_for("login_page"))
    conn = get_db()
    uid = g.user["id"]
    # удаляем розыгрыши аккаунта вместе со всеми связанными данными и картинками
    for r in conn.execute("SELECT id, image FROM giveaways WHERE owner_user_id=?",
                          (uid,)).fetchall():
        gid = safe(r, "id")
        for table in ("participants", "winners", "ratings", "banned"):
            conn.execute(f"DELETE FROM {table} WHERE giveaway_id=?", (gid,))
        delete_image(safe(r, "image"))
    conn.execute("DELETE FROM giveaways WHERE owner_user_id=?", (uid,))
    conn.execute("DELETE FROM users WHERE id=?", (uid,))
    conn.commit()
    resp = redirect(url_for("login_page"))
    resp.delete_cookie("rzgrsh_sess")
    flash("Аккаунт и все его розыгрыши удалены", "ok")
    return resp


@app.route("/")
def index():
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    rows = conn.execute(
        "SELECT * FROM giveaways WHERE owner_user_id=? "
        "OR (owner_user_id IS NULL AND owner_device=?) ORDER BY id DESC",
        (g.user["id"], g.device)).fetchall()
    items = []
    for row in rows:
        d = to_dict(row)
        d.update(giveaway_stats(conn, safe(row, "id")))
        items.append(d)
    return page(T_INDEX, "Панель организатора", items=items,
                open_create=bool(request.args.get("new")))


@app.route("/create", methods=["POST"])
def create():
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    title = request.form.get("title", "").strip()
    if not title:
        flash("Укажите название розыгрыша", "err")
        return redirect(url_for("index", new=1))
    if forbid_text(title) or forbid_text(request.form.get("description", "")) \
            or forbid_text(request.form.get("prize", "")) \
            or forbid_text(request.form.get("button_text", "")):
        flash(FORBIDDEN_MSG, "err")
        return redirect(url_for("index", new=1))
    end_dt = parse_dt(request.form.get("end_time", ""))
    if end_dt is None or end_dt <= datetime.now():
        flash("Укажите корректные дату и время завершения в будущем", "err")
        return redirect(url_for("index", new=1))
    prize_count = max(1, min(to_int(request.form.get("prize_count"), 1), 500))
    token = secrets.token_urlsafe(12)
    admin_token = secrets.token_urlsafe(18)
    conn.execute(
        "INSERT INTO giveaways (token, admin_token, owner_device, owner_user_id, "
        "title, description, prize, prize_count, end_time, button_text, image, "
        "created_at, finished) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,0)",
        (token, admin_token, g.device, g.user["id"], title,
         request.form.get("description", "").strip(),
         request.form.get("prize", "").strip(),
         prize_count,
         end_dt.isoformat(timespec="minutes"),
         request.form.get("button_text", "").strip() or "Участвовать",
         save_image(request.files.get("image")),
         datetime.now().isoformat(timespec="seconds")))
    conn.commit()
    flash("Розыгрыш создан. Скопируйте ссылку и отправьте участникам.", "ok")
    return redirect(url_for("manage", admin_token=admin_token))


def load_giveaway(conn, token):
    if not token:
        return None
    return conn.execute("SELECT * FROM giveaways WHERE token=?",
                        (token,)).fetchone()


@app.route("/img/<path:name>")
def img(name):
    return send_from_directory(UPLOAD_DIR, name, conditional=True)


@app.route("/g/<token>")
def giveaway_page(token):
    conn = get_db()
    row = load_giveaway(conn, token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    joined_row = conn.execute(
        "SELECT id FROM participants WHERE giveaway_id=? AND device_id=?",
        (gid, g.device)).fetchone()
    joined = joined_row is not None
    banned = conn.execute("SELECT 1 FROM banned WHERE giveaway_id=? AND device_id=?",
                          (gid, g.device)).fetchone()
    rating = conn.execute("SELECT * FROM ratings WHERE giveaway_id=? AND device_id=?",
                          (gid, g.device)).fetchone()
    winners = conn.execute(
        "SELECT p.name FROM winners w JOIN participants p ON p.id=w.participant_id "
        "WHERE w.giveaway_id=? ORDER BY w.place", (gid,)).fetchall()
    my_pid = safe(joined_row, "id") if joined else None
    is_winner = False
    if my_pid is not None:
        for w in conn.execute("SELECT participant_id FROM winners WHERE giveaway_id=?",
                              (gid,)).fetchall():
            if to_int(safe(w, "participant_id")) == my_pid:
                is_winner = True
                break
    end_ts = None
    if not safe(row, "finished"):
        d = parse_dt(safe(row, "end_time"))
        if d is not None:
            end_ts = int(d.timestamp() * 1000)
    is_owner = (safe(row, "owner_device") == g.device) or \
               (g.user is not None and safe(row, "owner_user_id") == g.user["id"])
    return page(T_GIVEAWAY, safe(row, "title"),
                r=to_dict(row),
                stats=giveaway_stats(conn, gid),
                joined=joined,
                banned=banned is not None,
                rating=to_dict(rating),
                end_ts=end_ts,
                is_owner=is_owner,
                is_winner=is_winner,
                participants=get_participants(conn, gid),
                reviews=get_reviews(conn, gid),
                winners=[to_dict(w) for w in winners])


@app.route("/g/<token>/join", methods=["POST"])
def join(token):
    conn = get_db()
    row = load_giveaway(conn, token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    if safe(row, "finished"):
        flash("Розыгрыш уже завершён — участие закрыто", "err")
        return redirect(url_for("giveaway_page", token=token))
    is_owner_dev = safe(row, "owner_device") == g.device
    is_owner_acc = g.user is not None and safe(row, "owner_user_id") == g.user["id"]
    if is_owner_dev or is_owner_acc:
        flash("Вы — организатор этого розыгрыша, участвовать в нём нельзя", "err")
        return redirect(url_for("giveaway_page", token=token))
    if conn.execute("SELECT 1 FROM banned WHERE giveaway_id=? AND device_id=?",
                    (gid, g.device)).fetchone():
        flash("Вы не можете участвовать: вас удалил организатор", "err")
        return redirect(url_for("giveaway_page", token=token))
    if conn.execute("SELECT 1 FROM participants WHERE giveaway_id=? AND device_id=?",
                    (gid, g.device)).fetchone():
        flash("С этого устройства вы уже участвуете в этом розыгрыше", "err")
        return redirect(url_for("giveaway_page", token=token))
    name = request.form.get("name", "").strip()[:80]
    if not NAME_RE.match(name):
        flash("Укажите своё настоящее имя (только буквы, пробел и дефис)", "err")
        return redirect(url_for("giveaway_page", token=token))
    if forbid_text(name):
        flash(FORBIDDEN_MSG, "err")
        return redirect(url_for("giveaway_page", token=token))
    if conn.execute("SELECT 1 FROM participants WHERE giveaway_id=? AND lower(name)=lower(?)",
                    (gid, name)).fetchone():
        flash("Имя уже занято в этом розыгрыше — добавьте фамилию или инициал", "err")
        return redirect(url_for("giveaway_page", token=token))
    conn.execute("INSERT INTO participants (giveaway_id, name, device_id, joined_at) "
                 "VALUES (?,?,?,?)",
                 (gid, name, g.device,
                  datetime.now().isoformat(timespec="seconds")))
    conn.commit()
    flash("Заявка принята!", "ok")
    return redirect(url_for("giveaway_page", token=token))


@app.route("/g/<token>/rate", methods=["POST"])
def rate(token):
    conn = get_db()
    row = load_giveaway(conn, token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    part = conn.execute("SELECT * FROM participants WHERE giveaway_id=? AND device_id=?",
                        (gid, g.device)).fetchone()
    if part is None:
        flash("Оценить розыгрыш может только участник", "err")
        return redirect(url_for("giveaway_page", token=token))
    stars = to_int(request.form.get("stars"), 0)
    if stars < 1 or stars > 5:
        flash("Поставьте оценку от 1 до 5 звёзд", "err")
        return redirect(url_for("giveaway_page", token=token))
    review = request.form.get("review", "").strip()[:1000]
    if forbid_text(review):
        flash(FORBIDDEN_MSG, "err")
        return redirect(url_for("giveaway_page", token=token))
    now = datetime.now().isoformat(timespec="seconds")
    existing = conn.execute("SELECT id FROM ratings WHERE giveaway_id=? AND device_id=?",
                            (gid, g.device)).fetchone()
    if existing is not None:
        conn.execute("UPDATE ratings SET stars=?, review=?, name=?, created_at=? "
                     "WHERE id=?",
                     (stars, review, safe(part, "name"), now, safe(existing, "id")))
    else:
        conn.execute("INSERT INTO ratings (giveaway_id, participant_id, device_id, "
                     "name, stars, review, created_at) VALUES (?,?,?,?,?,?,?)",
                     (gid, safe(part, "id"), g.device, safe(part, "name"),
                      stars, review, now))
    conn.commit()
    flash("Спасибо за оценку!", "ok")
    return redirect(url_for("giveaway_page", token=token))


@app.route("/v/<int:gid>")
def view(gid):
    conn = get_db()
    row = conn.execute("SELECT * FROM giveaways WHERE id=?", (gid,)).fetchone()
    if row is None:
        abort(404)
    winners = conn.execute(
        "SELECT p.name FROM winners w JOIN participants p ON p.id=w.participant_id "
        "WHERE w.giveaway_id=? ORDER BY w.place", (gid,)).fetchall()
    return page(T_VIEW, safe(row, "title"),
                r=to_dict(row),
                stats=giveaway_stats(conn, gid),
                winners=[to_dict(w) for w in winners],
                participants=get_participants(conn, gid),
                reviews=get_reviews(conn, gid))


def load_by_admin(conn, admin_token):
    if not admin_token:
        return None
    return conn.execute("SELECT * FROM giveaways WHERE admin_token=?",
                        (admin_token,)).fetchone()


@app.route("/manage/<admin_token>")
def manage(admin_token):
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    row = load_by_admin(conn, admin_token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    participants = conn.execute("SELECT * FROM participants WHERE giveaway_id=? "
                                "ORDER BY id", (gid,)).fetchall()
    winners = conn.execute(
        "SELECT p.name FROM winners w JOIN participants p ON p.id=w.participant_id "
        "WHERE w.giveaway_id=? ORDER BY w.place", (gid,)).fetchall()

    winner_pids = {to_int(safe(w, "participant_id"))
                   for w in conn.execute("SELECT participant_id FROM winners "
                                         "WHERE giveaway_id=?", (gid,)).fetchall()}

    parts = []
    for i, p in enumerate(participants, start=1):
        d = to_dict(p)
        rt = conn.execute("SELECT stars, review FROM ratings "
                          "WHERE giveaway_id=? AND participant_id=?",
                          (gid, safe(p, "id"))).fetchone()
        s = to_int(safe(rt, "stars"), 0) if rt else 0
        d["stars_str"] = stars_str(s)
        d["review"] = (safe(rt, "review") or "") if rt else ""
        d["num"] = i
        d["won"] = safe(p, "id") in winner_pids
        parts.append(d)

    stars_dist = {i: 0 for i in range(1, 6)}
    for row_s in conn.execute("SELECT stars, COUNT(*) AS c FROM ratings "
                              "WHERE giveaway_id=? AND stars BETWEEN 1 AND 5 "
                              "GROUP BY stars", (gid,)).fetchall():
        stars_dist[to_int(safe(row_s, "stars"), 0)] = to_int(safe(row_s, "c"), 0)
    stars_max = max(stars_dist.values()) or 1
    stars_bars = [{"label": f"{s}★", "cnt": stars_dist[s],
                   "pct": int(stars_dist[s] / stars_max * 100)}
                  for s in (5, 4, 3, 2, 1)]

    joins = Counter()
    for p in participants:
        j = safe(p, "joined_at") or ""
        if len(j) >= 10:
            joins[j[:10]] += 1
    daily = []
    today = datetime.now().date()
    for i in range(6, -1, -1):
        d = today - timedelta(days=i)
        daily.append({"label": d.strftime("%d.%m"), "cnt": joins.get(d.isoformat(), 0)})
    daily_max = max(x["cnt"] for x in daily) or 1
    for x in daily:
        x["pct"] = int(x["cnt"] / daily_max * 100)

    p_link = request.host_url.rstrip("/") + url_for("giveaway_page",
                                                    token=safe(row, "token"))
    return page(T_MANAGE, "Управление розыгрышем",
                r=to_dict(row),
                stats=giveaway_stats(conn, gid),
                participants=parts,
                winners=[to_dict(w) for w in winners],
                stars_bars=stars_bars,
                daily_bars=daily,
                p_link=p_link)


@app.route("/manage/<admin_token>/export")
def export(admin_token):
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    row = load_by_admin(conn, admin_token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    buf = io.StringIO()
    writer = csv.writer(buf, delimiter=";")
    writer.writerow(["№", "Имя", "Дата входа", "Устройство"])
    for i, p in enumerate(conn.execute(
            "SELECT * FROM participants WHERE giveaway_id=? ORDER BY id",
            (gid,)).fetchall(), start=1):
        writer.writerow([i, safe(p, "name") or "Аноним",
                         fmt_dt(safe(p, "joined_at")), safe(p, "device_id")])
    data = "\ufeff" + buf.getvalue()
    resp = app.response_class(data, mimetype="text/csv")
    resp.headers["Content-Disposition"] = f"attachment; filename=participants_{gid}.csv"
    return resp


@app.route("/manage/<admin_token>/edit", methods=["GET", "POST"])
def edit(admin_token):
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    row = load_by_admin(conn, admin_token)
    if row is None:
        abort(404)
    if request.method == "POST":
        title = request.form.get("title", "").strip()
        if not title:
            flash("Укажите название розыгрыша", "err")
            return redirect(url_for("edit", admin_token=admin_token))
        if forbid_text(title) or forbid_text(request.form.get("description", "")) \
                or forbid_text(request.form.get("prize", "")) \
                or forbid_text(request.form.get("button_text", "")):
            flash(FORBIDDEN_MSG, "err")
            return redirect(url_for("edit", admin_token=admin_token))
        end_dt = parse_dt(request.form.get("end_time", ""))
        if end_dt is None or end_dt <= datetime.now():
            flash("Укажите дату и время завершения в будущем", "err")
            return redirect(url_for("edit", admin_token=admin_token))
        prize_count = max(1, min(to_int(request.form.get("prize_count"), 1), 500))
        new_image = save_image(request.files.get("image"))
        old_image = safe(row, "image")
        if new_image:
            delete_image(old_image)
        conn.execute("UPDATE giveaways SET title=?, description=?, prize=?, "
                     "prize_count=?, end_time=?, button_text=?, image=? WHERE id=?",
                     (title,
                      request.form.get("description", "").strip(),
                      request.form.get("prize", "").strip(),
                      prize_count,
                      end_dt.isoformat(timespec="minutes"),
                      request.form.get("button_text", "").strip() or "Участвовать",
                      new_image if new_image else old_image,
                      safe(row, "id")))
        conn.commit()
        flash("Изменения сохранены", "ok")
        return redirect(url_for("manage", admin_token=admin_token))
    d = parse_dt(safe(row, "end_time"))
    end_value = d.strftime("%Y-%m-%dT%H:%M") if d else ""
    return page(T_EDIT, "Редактирование", r=to_dict(row), end_value=end_value)


@app.route("/manage/<admin_token>/finish", methods=["POST"])
def finish(admin_token):
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    row = load_by_admin(conn, admin_token)
    if row is None:
        abort(404)
    if safe(row, "finished"):
        flash("Розыгрыш уже завершён", "ok")
    else:
        finish_giveaway(conn, safe(row, "id"))
        conn.commit()
        flash("Розыгрыш завершён, победители выбраны", "ok")
    return redirect(url_for("manage", admin_token=admin_token))


@app.route("/manage/<admin_token>/delete", methods=["POST"])
def delete(admin_token):
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    row = load_by_admin(conn, admin_token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    for table in ("participants", "winners", "ratings", "banned"):
        conn.execute(f"DELETE FROM {table} WHERE giveaway_id=?", (gid,))
    conn.execute("DELETE FROM giveaways WHERE id=?", (gid,))
    conn.commit()
    delete_image(safe(row, "image"))
    flash("Розыгрыш удалён", "ok")
    return redirect(url_for("index"))


@app.route("/manage/<admin_token>/remove/<int:pid>", methods=["POST"])
def remove(admin_token, pid):
    r = require_login_redirect()
    if r:
        return r
    conn = get_db()
    row = load_by_admin(conn, admin_token)
    if row is None:
        abort(404)
    gid = safe(row, "id")
    part = conn.execute("SELECT * FROM participants WHERE id=? AND giveaway_id=?",
                        (pid, gid)).fetchone()
    if part is None:
        flash("Участник не найден", "err")
        return redirect(url_for("manage", admin_token=admin_token))
    device_id = safe(part, "device_id")
    conn.execute("DELETE FROM participants WHERE id=?", (pid,))
    conn.execute("DELETE FROM ratings WHERE giveaway_id=? AND participant_id=?",
                 (gid, pid))
    conn.execute("DELETE FROM winners WHERE giveaway_id=? AND participant_id=?",
                 (gid, pid))
    if device_id:
        conn.execute("INSERT INTO banned (giveaway_id, device_id) VALUES (?,?)",
                     (gid, device_id))
    conn.commit()
    flash("Участник удалён и больше не сможет перезайти", "ok")
    return redirect(url_for("manage", admin_token=admin_token))


@app.errorhandler(404)
def not_found(e):
    return page(T_404, "Страница не найдена"), 404


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", 5000)))
