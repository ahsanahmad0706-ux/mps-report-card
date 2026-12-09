"""MODEL PUBLIC SCHOOL — multi-teacher report card portal.

Teachers sign in, enter marks for their assigned class, and download A4
report cards. Administrators can work with every class, inspect school
statistics, and download a whole-school PDF.

Run: streamlit run app.py
"""

from __future__ import annotations

import base64
import hashlib
import hmac
import io
import json
import os
import re
import secrets
from collections import defaultdict
from contextlib import contextmanager
from datetime import date, datetime, timedelta
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd
import streamlit as st
from jinja2 import Environment, FileSystemLoader, select_autoescape
from sqlalchemy import bindparam, create_engine, text
from sqlalchemy.engine import Engine

ROOT = Path(__file__).resolve().parent
TEMPLATE_NAME = "report_template.html"

DEFAULT_SUBJECTS: tuple[tuple[str, str], ...] = (
    ("ENG2", "English Language"),
    ("ENG1", "English Literature"),
    ("EDR", "English Dict./Read. & Recit."),
    ("HIN2", "Hindi Language"),
    ("HIN1", "Hindi Literature"),
    ("HDR", "Hindi Dict./Read. & Recit."),
    ("MATH", "Mathematics"),
    ("SCI", "Science"),
    ("CS", "Computer Science"),
    ("MS", "Moral Science"),
    ("S.ST", "Social Study"),
    ("GK", "General Knowledge"),
    ("IS", "Islamic Studies"),
)

NURSERY_SUBJECTS: tuple[tuple[str, str], ...] = (
    ("ENG-W", "English Written"),
    ("HIN-W", "Hindi Written"),
    ("MATH-W", "Maths Written"),
    ("URDU-W", "Urdu Written"),
)
NURSERY_GRADING: tuple[str, ...] = (
    "English Oral",
    "Hindi Oral",
    "Maths Oral",
    "Urdu Oral",
    "Islamic Studies",
    "Drawing",
    "Conversation",
)

LKG_SUBJECTS: tuple[tuple[str, str], ...] = (
    ("ENG-W", "English Written"),
    ("ENG-O", "English Oral"),
    ("HIN-W", "Hindi Written"),
    ("HIN-O", "Hindi Oral"),
    ("MATH-W", "Maths Written"),
    ("URDU-W", "Urdu Written"),
)
LKG_GRADING: tuple[str, ...] = (
    "Science & G.K.",
    "Islamic Studies",
    "Drawing",
    "Conversation",
)

UKG_SUBJECTS: tuple[tuple[str, str], ...] = (
    ("ENG-W", "English Written"),
    ("HIN-W", "Hindi Written"),
    ("MATH-W", "Maths Written"),
    ("URDU-W", "Urdu Written"),
    ("EVS", "EVS"),
    ("COMP", "Computer"),
)
UKG_GRADING: tuple[str, ...] = (
    "English Oral",
    "Hindi Oral",
    "Islamic Studies",
    "Drawing",
    "Conversation",
)

DEFAULT_CO_SCHOLASTIC: tuple[str, ...] = ("Conversation", "S.U.P.W", "Art", "Urdu")

TERMS = ("1st Term", "2nd Term", "Term 3")
PRINT_TERMS = ("1st Term", "2nd Term", "Term 3", "Final Term")
LEGACY_TERM_ALIASES = {
    "1st Term": ("1st Term", "Term-1"),
    "2nd Term": ("2nd Term", "Term-2"),
    "Term 3": ("Term 3", "Final Term"),
}

GRADE_BANDS = (
    (Decimal("91"), "A+", "91-100", "g-a"),
    (Decimal("81"), "A", "81-90", "g-a"),
    (Decimal("71"), "B+", "71-80", "g-b"),
    (Decimal("61"), "B", "61-70", "g-b"),
    (Decimal("51"), "C+", "51-60", "g-c"),
    (Decimal("41"), "C", "41-50", "g-c"),
    (Decimal("33"), "D", "33-40", "g-d"),
    (Decimal("0"), "E", "Below 33", "g-e"),
)
GRADE_LETTERS = {label for _minimum, label, _range, _css in GRADE_BANDS}
CSS_BY_GRADE = {label: css for _minimum, label, _range, css in GRADE_BANDS}

MAX_UT = 20
MAX_TERM = 80
UT_OUT_OF = MAX_UT * len(DEFAULT_SUBJECTS)
TERM_OUT_OF = MAX_TERM * len(DEFAULT_SUBJECTS)
OBT_OUT_OF = 100 * len(DEFAULT_SUBJECTS)
PASS_PERCENT = Decimal("33")
PBKDF2_ITERATIONS = 200_000
REMARK_LIMIT = 280

STUDENT_COLUMNS = """
    s.id, s.sr_no, s.roll_no, s.pen, s.full_name, s.gender, s.father_name,
    s.mother_name, s.mobile_no, s.dob, s.class_name, c.class_rank_order
"""
GENDER_OPTIONS = ("", "Boy", "Girl")
HEADER_ALIASES = {
    "name": "full_name",
    "student": "full_name",
    "student_name": "full_name",
    "sex": "gender",
    "boy_girl": "gender",
    "father": "father_name",
    "fathers_name": "father_name",
    "mother": "mother_name",
    "mothers_name": "mother_name",
    "class": "class_name",
    "classname": "class_name",
    "sr": "sr_no",
    "srno": "sr_no",
    "sr_number": "sr_no",
    "roll": "roll_no",
    "rollno": "roll_no",
    "roll_number": "roll_no",
    "mobile": "mobile_no",
    "mobile_number": "mobile_no",
    "phone": "mobile_no",
    "phone_no": "mobile_no",
    "date_of_birth": "dob",
    "birth_date": "dob",
    "pen_no": "pen",
    "permanent_education_number": "pen",
}
CSV_TEMPLATE = (
    "sr_no,roll_no,pen,full_name,gender,father_name,mother_name,mobile_no,dob,class_name\n"
)
plt.rcParams.update({"font.family": "DejaVu Sans", "axes.linewidth": 0.6})


def class_config(class_name: str | None) -> dict:
    name = (class_name or "").strip()
    if name == "Nursery":
        return {
            "subjects": NURSERY_SUBJECTS,
            "grading": NURSERY_GRADING,
            "grading_title": "Grading Subjects",
            "has_ut": False,
        }
    if name == "LKG":
        return {
            "subjects": LKG_SUBJECTS,
            "grading": LKG_GRADING,
            "grading_title": "Grading Subjects",
            "has_ut": False,
        }
    if name == "UKG":
        return {
            "subjects": UKG_SUBJECTS,
            "grading": UKG_GRADING,
            "grading_title": "Grading Subjects",
            "has_ut": True,
        }
    return {
        "subjects": DEFAULT_SUBJECTS,
        "grading": DEFAULT_CO_SCHOLASTIC,
        "grading_title": "Co-Scholastic Areas",
        "has_ut": True,
    }


def term_max_marks(class_name: str | None, term: str) -> int:
    cfg = class_config(class_name)
    if cfg["has_ut"]:
        return 100
    return 50 if term in ("1st Term", "2nd Term", "Term-1", "Term-2") else 100


def canonical_term_name(raw_term: str | None) -> str:
    val = (raw_term or "").strip()
    if val in ("1st Term", "Term-1"):
        return "1st Term"
    if val in ("2nd Term", "Term-2"):
        return "2nd Term"
    if val in ("Term 3", "Final Term"):
        return "Term 3"
    return val


def fmt_dec(value: Decimal) -> str:
    text_val = f"{value:.1f}"
    return text_val[:-2] if text_val.endswith(".0") else text_val


def hash_password(password: str, *, salt: str | None = None, iterations: int = PBKDF2_ITERATIONS) -> str:
    if salt is None:
        salt = secrets.token_hex(8)
    digest = hashlib.pbkdf2_hmac(
        "sha256",
        password.encode("utf-8"),
        salt.encode("utf-8"),
        iterations,
    )
    return f"pbkdf2_sha256${iterations}${salt}${digest.hex()}"


def verify_password(password: str, stored: str) -> bool:
    try:
        algorithm, iterations, salt, _digest = stored.split("$")
        if algorithm != "pbkdf2_sha256":
            return False
        check = hash_password(password, salt=salt, iterations=int(iterations))
    except (ValueError, AttributeError):
        return False
    return hmac.compare_digest(check, stored)


def grade_meta(score: Decimal | int | float | None, max_score: int = 100) -> tuple[str, str]:
    if score is None:
        return "", ""
    value = Decimal(str(score))
    if max_score > 0 and max_score != 100:
        value = (value * Decimal(100) / Decimal(max_score)).quantize(
            Decimal("0.01"),
            rounding=ROUND_HALF_UP,
        )
    for minimum, label, _range, css in GRADE_BANDS:
        if value >= minimum:
            return label, css
    return "E", "g-e"


def grade_for(score: Decimal | int | float | None, max_score: int = 100) -> str:
    return grade_meta(score, max_score)[0]


def percentage_of(total: int, out_of: int = OBT_OUT_OF) -> Decimal:
    if out_of <= 0:
        return Decimal("0.00")
    return (Decimal(total) * Decimal(100) / Decimal(out_of)).quantize(
        Decimal("0.01"),
        rounding=ROUND_HALF_UP,
    )


def result_label(percentage: Decimal) -> str:
    if percentage >= PASS_PERCENT:
        return "PASSED"
    return "NEEDS IMPROVEMENT"


def assign_ranks(scored: list[dict]) -> dict[int, int]:
    """Competition rank on total marks. Equal totals share a rank."""
    ordered = sorted(scored, key=lambda row: (-row["total"], row["full_name"].lower(), row["id"]))
    ranks: dict[int, int] = {}
    previous_total = None
    previous_rank = 0
    for index, row in enumerate(ordered, start=1):
        if row["total"] != previous_total:
            previous_rank = index
            previous_total = row["total"]
        ranks[row["id"]] = previous_rank
    return ranks


def as_dict(value) -> dict:
    if value is None:
        return {}
    if isinstance(value, str):
        value = json.loads(value) if value.strip() else {}
    if isinstance(value, dict):
        return value
    return {}


def clamp_mark(raw, limit: int) -> int | None:
    if raw is None or raw == "":
        return None
    try:
        value = int(round(float(raw)))
    except (TypeError, ValueError):
        return None
    return max(0, min(limit, value))


def subject_parts(
    marks_json,
    code: str,
    *,
    has_ut: bool = True,
    max_single: int = 100,
) -> tuple[int | None, int | None]:
    part = as_dict(marks_json).get(code)
    if not isinstance(part, dict):
        return None, None
    if has_ut:
        return clamp_mark(part.get("ut1"), MAX_UT), clamp_mark(part.get("term"), MAX_TERM)
    return None, clamp_mark(part.get("term"), max_single)


def total_obtained(
    marks_json,
    subjects: tuple[tuple[str, str], ...] = DEFAULT_SUBJECTS,
    *,
    has_ut: bool = True,
    max_single: int = 100,
) -> int:
    total = 0
    for code, _name in subjects:
        ut, term_mark = subject_parts(marks_json, code, has_ut=has_ut, max_single=max_single)
        total += (ut or 0) + (term_mark or 0)
    return total


def subject_score_list(
    marks_json,
    subjects: tuple[tuple[str, str], ...] = DEFAULT_SUBJECTS,
    *,
    has_ut: bool = True,
    max_single: int = 100,
) -> list[int]:
    scores = []
    for code, _name in subjects:
        ut, term_mark = subject_parts(marks_json, code, has_ut=has_ut, max_single=max_single)
        scores.append((ut or 0) + (term_mark or 0))
    return scores


def chart_base64(
    term_series: list[tuple[str, list[int]]],
    codes: list[str],
    y_max: int = 100,
) -> str:
    positions = list(range(len(codes)))
    fig, ax = plt.subplots(figsize=(8.2, 1.38), dpi=150)
    colors = ["#0b3a66", "#d0892b", "#1e7a46"]
    text_colors = ["#ffffff", "#1c2b3a", "#ffffff"]
    try:
        n_series = len(term_series)
        total_width = 0.72 if n_series > 1 else 0.55
        bar_w = total_width / max(1, n_series)
        for idx, (label, scores) in enumerate(term_series):
            offset = (idx - (n_series - 1) / 2) * bar_w
            bars = ax.bar(
                [pos + offset for pos in positions],
                scores,
                width=bar_w * 0.92,
                color=colors[idx % len(colors)],
                label=label,
            )
            _annotate_bars(ax, bars, text_colors[idx % len(text_colors)], y_max)

        ax.set_ylim(0, y_max)
        if y_max == 50:
            ax.set_yticks([0, 10, 20, 30, 40, 50])
        else:
            ax.set_yticks([0, 20, 40, 60, 80, 100])
        ax.set_ylabel("Marks", fontsize=7)
        ax.set_xticks(positions)
        ax.set_xticklabels(codes, fontsize=5.8)
        ax.tick_params(axis="y", labelsize=6)
        ax.yaxis.grid(True, linestyle="--", linewidth=0.4, color="#c5ced8")
        ax.set_axisbelow(True)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.legend(
            loc="upper center",
            bbox_to_anchor=(0.5, -0.24),
            ncol=3,
            frameon=False,
            fontsize=7,
            borderaxespad=0,
        )
        fig.subplots_adjust(bottom=0.30, top=0.96, left=0.07, right=0.995)
        buffer = io.BytesIO()
        fig.savefig(buffer, format="png", bbox_inches="tight", facecolor="white")
        return base64.b64encode(buffer.getvalue()).decode("ascii")
    finally:
        plt.close(fig)


def _annotate_bars(ax, bars, text_color: str, y_max: int = 100) -> None:
    threshold = y_max * 0.18
    for bar in bars:
        height = bar.get_height()
        label = str(int(round(height)))
        x = bar.get_x() + bar.get_width() / 2
        if height >= threshold:
            ax.text(
                x,
                height / 2,
                label,
                ha="center",
                va="center",
                color=text_color,
                fontsize=6.0,
                fontweight="bold",
            )
        else:
            ax.text(
                x,
                min(height + y_max * 0.025, y_max * 0.96),
                label,
                ha="center",
                va="bottom",
                color="#1c2b3a",
                fontsize=5.8,
            )


def fmt_date(value) -> str:
    if value is None or value == "":
        return ""
    if isinstance(value, datetime):
        value = value.date()
    if isinstance(value, date):
        return value.strftime("%d-%m-%Y")
    text_value = str(value).strip()
    if not text_value:
        return ""
    try:
        return datetime.fromisoformat(text_value[:10]).strftime("%d-%m-%Y")
    except ValueError:
        return text_value


def show_text(value) -> str:
    if value is None:
        return ""
    return str(value).strip()


def none_if_blank(value):
    if value is None:
        return None
    try:
        if pd.isna(value):
            return None
    except (TypeError, ValueError):
        pass
    text_value = str(value).strip()
    if not text_value or text_value.lower() in {"nan", "none", "nat"}:
        return None
    return text_value


def normalize_gender(value) -> str | None:
    raw = none_if_blank(value)
    if raw is None:
        return None
    token = raw.strip().lower()
    if token in {"m", "male", "boy", "boys", "b"}:
        return "Boy"
    if token in {"f", "female", "girl", "girls", "g"}:
        return "Girl"
    return raw.strip().title()


def parse_dob(value) -> date | None:
    if value is None or value == "":
        return None
    if isinstance(value, datetime):
        parsed = value.date()
    elif isinstance(value, date):
        parsed = value
    else:
        text_value = str(value).strip()
        if not text_value or text_value.lower() in {"nan", "none", "nat"}:
            return None
        if re.fullmatch(r"\d+(\.0+)?", text_value):
            serial = int(float(text_value))
            if not 20000 <= serial <= 80000:
                raise ValueError(f"could not read the date '{value}'")
            parsed = (datetime(1899, 12, 30) + timedelta(days=serial)).date()
        else:
            token = text_value.split()[0].replace(".", "-").replace("/", "-")
            parsed = None
            for fmt in ("%Y-%m-%d", "%d-%m-%Y", "%d-%m-%y"):
                try:
                    parsed = datetime.strptime(token, fmt).date()
                    break
                except ValueError:
                    continue
            if parsed is None:
                raise ValueError(f"could not read the date '{value}'")
    if parsed > date.today():
        raise ValueError("date of birth is in the future")
    return parsed


def database_url() -> str:
    url = ""
    try:
        url = str(st.secrets.get("DATABASE_URL", "")).strip()
    except Exception:
        url = ""
    if not url:
        url = os.environ.get("DATABASE_URL", "").strip()
    if url.startswith("postgres://"):
        url = "postgresql://" + url[len("postgres://") :]
    return url


def database_url_ready(url: str) -> bool:
    if not url.startswith("postgresql://"):
        return False
    markers = ("YOUR_PASSWORD", "YOUR_PROJECT", "postgresql://...")
    return not any(marker in url for marker in markers)


def public_db_error(exc: Exception) -> str:
    return re.sub(r"://[^@\s]+@", "://***@", str(exc))


@st.cache_resource
def get_engine(url: str) -> Engine:
    return create_engine(
        url,
        pool_pre_ping=True,
        pool_recycle=300,
        pool_size=5,
        max_overflow=5,
        connect_args={"connect_timeout": 15},
    )


@contextmanager
def db():
    engine = get_engine(database_url())
    with engine.begin() as conn:
        yield conn


def tables_ready(conn) -> bool:
    row = conn.execute(
        text(
            """
            SELECT to_regclass('public.classes') AS classes,
                   to_regclass('public.teachers') AS teachers,
                   to_regclass('public.students') AS students,
                   to_regclass('public.term_records') AS term_records
            """
        )
    ).mappings().one()
    if not all(row.values()):
        return False
    has_gender = conn.execute(
        text(
            """
            SELECT 1
            FROM information_schema.columns
            WHERE table_schema = 'public'
              AND table_name = 'students'
              AND column_name = 'gender'
            """
        )
    ).first()
    if not has_gender:
        conn.execute(text("ALTER TABLE students ADD COLUMN IF NOT EXISTS gender TEXT"))
    return True


def authenticate(username: str, password: str) -> dict | None:
    username = username.strip().lower()
    if not username or not password:
        return None
    with db() as conn:
        row = conn.execute(
            text(
                """
                SELECT id, username, password_hash, full_name, role, assigned_class
                FROM teachers
                WHERE username = :username
                """
            ),
            {"username": username},
        ).mappings().first()
    stored = row["password_hash"] if row else (
        "pbkdf2_sha256$200000$a1b2c3d4e5f67890$"
        "6d1ac6e060417b3f712fb29c1f3a1669848359bc350d04f0f678a4e80a63ebb1"
    )
    if not verify_password(password, stored) or row is None:
        return None
    return {
        "id": row["id"],
        "username": row["username"],
        "full_name": row["full_name"],
        "role": row["role"],
        "assigned_class": row["assigned_class"],
    }


@st.cache_data(ttl=300, show_spinner=False)
def _cached_all_class_names() -> list[str]:
    with db() as conn:
        rows = conn.execute(
            text("SELECT class_name FROM classes ORDER BY class_rank_order ASC")
        ).mappings().all()
    return [row["class_name"] for row in rows]


def class_names_for(conn, user: dict) -> list[str]:
    names = _cached_all_class_names()
    if user["role"] == "admin":
        return list(names)
    if user["assigned_class"] in names:
        return [user["assigned_class"]]
    return []


def can_access_class(user: dict, class_name: str) -> bool:
    return user["role"] == "admin" or class_name == user["assigned_class"]


@st.cache_data(ttl=300, show_spinner=False)
def _cached_students_query(class_name: str | None, student_id: int | None, school: bool) -> list[dict]:
    with db() as conn:
        if student_id is not None:
            rows = conn.execute(
                text(
                    f"""
                    SELECT {STUDENT_COLUMNS}
                    FROM students s
                    JOIN classes c ON c.class_name = s.class_name
                    WHERE s.id = :student_id
                    """
                ),
                {"student_id": student_id},
            ).mappings().all()
        elif school:
            rows = conn.execute(
                text(
                    f"""
                    SELECT {STUDENT_COLUMNS}
                    FROM students s
                    JOIN classes c ON c.class_name = s.class_name
                    ORDER BY c.class_rank_order ASC, LOWER(BTRIM(s.full_name)) ASC, s.id ASC
                    """
                )
            ).mappings().all()
        else:
            rows = conn.execute(
                text(
                    f"""
                    SELECT {STUDENT_COLUMNS}
                    FROM students s
                    JOIN classes c ON c.class_name = s.class_name
                    WHERE s.class_name = :class_name
                    ORDER BY LOWER(BTRIM(s.full_name)) ASC, s.id ASC
                    """
                ),
                {"class_name": class_name},
            ).mappings().all()
    return [dict(row) for row in rows]


def fetch_students(conn, *, class_name: str | None = None, student_id: int | None = None, school: bool = False) -> list[dict]:
    return [dict(row) for row in _cached_students_query(class_name, student_id, school)]


@st.cache_data(ttl=300, show_spinner=False)
def _cached_classmates_query(class_names: tuple[str, ...], term: str) -> list[dict]:
    if not class_names:
        return []
    aliases = list(LEGACY_TERM_ALIASES.get(term, (term,)))
    statement = text(
        """
        SELECT s.id, s.class_name, s.full_name, tr.term, tr.marks_json
        FROM students s
        LEFT JOIN term_records tr
          ON tr.student_id = s.id
         AND tr.term IN :terms
        WHERE s.class_name IN :class_names
        """
    ).bindparams(
        bindparam("class_names", expanding=True),
        bindparam("terms", expanding=True),
    )
    with db() as conn:
        rows = conn.execute(statement, {"terms": aliases, "class_names": list(class_names)}).mappings().all()
    return [dict(row) for row in rows]


def fetch_classmates(conn, class_names: list[str], term: str) -> list[dict]:
    if not class_names:
        return []
    return [dict(row) for row in _cached_classmates_query(tuple(class_names), term)]


@st.cache_data(ttl=300, show_spinner=False)
def _cached_all_terms_classmates_query(class_names: tuple[str, ...]) -> list[dict]:
    if not class_names:
        return []
    all_aliases = [
        alias
        for t_name in TERMS
        for alias in LEGACY_TERM_ALIASES.get(t_name, (t_name,))
    ]
    statement = text(
        """
        SELECT s.id, s.class_name, s.full_name, tr.term, tr.marks_json
        FROM students s
        LEFT JOIN term_records tr
          ON tr.student_id = s.id
         AND tr.term IN :terms
        WHERE s.class_name IN :class_names
        """
    ).bindparams(
        bindparam("class_names", expanding=True),
        bindparam("terms", expanding=True),
    )
    with db() as conn:
        rows = conn.execute(
            statement,
            {"terms": all_aliases, "class_names": list(class_names)},
        ).mappings().all()
    return [dict(row) for row in rows]


@st.cache_data(ttl=300, show_spinner=False)
def _cached_records_query(student_ids: tuple[int, ...]) -> list[dict]:
    if not student_ids:
        return []
    statement = text(
        """
        SELECT student_id, term, marks_json, co_scholastic_json, teacher_remark, result_date
        FROM term_records
        WHERE student_id IN :student_ids
        """
    ).bindparams(bindparam("student_ids", expanding=True))
    with db() as conn:
        rows = conn.execute(statement, {"student_ids": list(student_ids)}).mappings().all()
    return [dict(row) for row in rows]


def fetch_records(conn, student_ids: list[int]) -> list[dict]:
    if not student_ids:
        return []
    return [dict(row) for row in _cached_records_query(tuple(student_ids))]


@st.cache_data(ttl=300, show_spinner=False)
def _cached_single_record(student_id: int, term: str) -> dict | None:
    aliases = list(LEGACY_TERM_ALIASES.get(term, (term,)))
    statement = text(
        """
        SELECT marks_json, co_scholastic_json, teacher_remark, result_date
        FROM term_records
        WHERE student_id = :student_id AND term IN :terms
        ORDER BY CASE WHEN term = :exact_term THEN 0 ELSE 1 END
        LIMIT 1
        """
    ).bindparams(bindparam("terms", expanding=True))
    with db() as conn:
        row = conn.execute(
            statement,
            {"student_id": student_id, "terms": aliases, "exact_term": term},
        ).mappings().first()
    return dict(row) if row else None


@st.cache_data(ttl=300, show_spinner=False)
def _cached_teachers_list() -> list[dict]:
    with db() as conn:
        rows = conn.execute(
            text(
                """
                SELECT username, full_name, role, COALESCE(assigned_class, 'All classes') AS assigned_class
                FROM teachers
                ORDER BY role ASC, username ASC
                """
            )
        ).mappings().all()
    return [dict(row) for row in rows]


def collect_print_data(conn, students: list[dict], term: str) -> dict:
    if term not in PRINT_TERMS:
        raise ValueError("Choose 1st Term, 2nd Term, Term 3, or Final Term.")
    class_names = list(dict.fromkeys(student["class_name"] for student in students))
    rank_map: dict[int, int] = {}
    size_map: dict[str, int] = {}

    if term == "Final Term":
        grouped_all: dict[str, list[dict]] = defaultdict(list)
        for row in _cached_all_terms_classmates_query(tuple(class_names)):
            grouped_all[row["class_name"]].append(row)
        for class_name, rows in grouped_all.items():
            cfg = class_config(class_name)
            student_names: dict[int, str] = {}
            by_stu_term: dict[tuple[int, str], dict] = {}
            for row in rows:
                sid = row["id"]
                student_names[sid] = row["full_name"]
                if row["term"] is not None:
                    c_term = canonical_term_name(row["term"])
                    key = (sid, c_term)
                    if key not in by_stu_term or row["term"] == c_term:
                        by_stu_term[key] = row
            scored = []
            for sid, fname in student_names.items():
                sum_3 = 0
                for t_name in TERMS:
                    rec_row = by_stu_term.get((sid, t_name))
                    if rec_row and rec_row["marks_json"] is not None:
                        m_single = term_max_marks(class_name, t_name)
                        sum_3 += total_obtained(
                            rec_row["marks_json"],
                            cfg["subjects"],
                            has_ut=cfg["has_ut"],
                            max_single=m_single,
                        )
                scored.append({"id": sid, "full_name": fname, "total": sum_3})
            rank_map.update(assign_ranks(scored))
            size_map[class_name] = len(scored)
    else:
        grouped: dict[str, list[dict]] = defaultdict(list)
        for row in fetch_classmates(conn, class_names, term):
            grouped[row["class_name"]].append(row)
        for class_name, rows in grouped.items():
            cfg = class_config(class_name)
            max_single = term_max_marks(class_name, term)
            by_student: dict[int, dict] = {}
            for row in rows:
                if row["id"] not in by_student or row["marks_json"] is not None:
                    by_student[row["id"]] = row
            scored = [
                {
                    "id": row["id"],
                    "full_name": row["full_name"],
                    "total": total_obtained(
                        row["marks_json"],
                        cfg["subjects"],
                        has_ut=cfg["has_ut"],
                        max_single=max_single,
                    ),
                }
                for row in by_student.values()
            ]
            rank_map.update(assign_ranks(scored))
            size_map[class_name] = len(scored)

    records = fetch_records(conn, [student["id"] for student in students])
    record_map: dict[tuple[int, str], dict] = {}
    for row in records:
        c_term = canonical_term_name(row["term"])
        key = (row["student_id"], c_term)
        if key not in record_map or row["term"] == c_term:
            record_map[key] = row
    return {
        "students": students,
        "rank_map": rank_map,
        "size_map": size_map,
        "record_map": record_map,
        "term": term,
    }


def mark_rows(
    record: dict | None,
    subjects: tuple[tuple[str, str], ...],
    *,
    has_ut: bool = True,
    max_single: int = 100,
) -> tuple[list[dict], int, int, int]:
    marks = as_dict(record["marks_json"]) if record else {}
    rows = []
    ut_sum = 0
    term_sum = 0
    obt_sum = 0
    for code, name in subjects:
        if code not in marks:
            rows.append({"name": name, "ut": "—", "term": "—", "obt": "—", "grade": "—", "css": ""})
            continue
        ut, term_mark = subject_parts(marks, code, has_ut=has_ut, max_single=max_single)
        ut_value = 0 if ut is None else ut
        term_value = 0 if term_mark is None else term_mark
        obtained = ut_value + term_value if has_ut else term_value
        grade, css = grade_meta(obtained, max_single)
        ut_sum += ut_value
        term_sum += term_value
        obt_sum += obtained
        rows.append(
            {
                "name": name,
                "ut": str(ut_value),
                "term": str(term_value),
                "obt": str(obtained),
                "grade": grade,
                "css": css,
            }
        )
    return rows, ut_sum, term_sum, obt_sum


def make_card(student: dict, record: dict | None, chart: str, rank: int, class_size: int, term: str) -> dict:
    class_name = show_text(student.get("class_name"))
    cfg = class_config(class_name)
    class_subjects = cfg["subjects"]
    grading_areas = cfg["grading"]
    has_ut = cfg["has_ut"]
    max_single = term_max_marks(class_name, term)

    ut_out_of = MAX_UT * len(class_subjects)
    term_out_of = MAX_TERM * len(class_subjects)
    obt_out_of = max_single * len(class_subjects)

    rows, ut_sum, term_sum, obt_sum = mark_rows(
        record,
        class_subjects,
        has_ut=has_ut,
        max_single=max_single,
    )
    percentage = percentage_of(obt_sum, obt_out_of)
    total_grade, total_css = grade_meta(percentage, 100)
    result = result_label(percentage)

    co = as_dict(record["co_scholastic_json"]) if record else {}
    co_rows = []
    for area in grading_areas:
        grade = show_text(co.get(area)) or "—"
        co_rows.append({"area": area, "grade": grade, "css": CSS_BY_GRADE.get(grade, "")})
    remark = show_text(record.get("teacher_remark")) if record else ""
    return {
        "is_final": False,
        "chart": chart,
        "term": term,
        "has_ut": has_ut,
        "term_max": max_single,
        "total_max": str(obt_out_of),
        "grading_title": cfg["grading_title"],
        "full_name": show_text(student.get("full_name")),
        "father_name": show_text(student.get("father_name")),
        "mother_name": show_text(student.get("mother_name")),
        "sr_no": show_text(student.get("sr_no")),
        "roll_no": show_text(student.get("roll_no")),
        "mobile_no": show_text(student.get("mobile_no")),
        "dob": fmt_date(student.get("dob")),
        "class_name": class_name,
        "pen": show_text(student.get("pen")),
        "rows": rows,
        "total_ut": f"{ut_sum}/{ut_out_of}",
        "total_term": f"{term_sum}/{term_out_of}",
        "total_obt": f"{obt_sum}/{obt_out_of}",
        "total_grade": total_grade,
        "total_css": total_css,
        "co_scholastic": co_rows,
        "total_display": f"{obt_sum}/{obt_out_of}",
        "percentage": f"{percentage:.2f}%",
        "result": result,
        "result_css": "pass" if result == "PASSED" else "fail",
        "rank": f"{rank}/{class_size}",
        "result_date": fmt_date(record.get("result_date")) if record else "",
        "remark": remark or "—",
    }


def make_final_card(
    student: dict,
    records_by_term: dict[str, dict | None],
    chart: str,
    rank: int,
    class_size: int,
) -> dict:
    class_name = show_text(student.get("class_name"))
    cfg = class_config(class_name)
    class_subjects = cfg["subjects"]
    grading_areas = cfg["grading"]
    has_ut = cfg["has_ut"]

    t1_max = term_max_marks(class_name, "1st Term")
    t2_max = term_max_marks(class_name, "2nd Term")
    t3_max = term_max_marks(class_name, "Term 3")

    m1 = as_dict(records_by_term["1st Term"]["marks_json"]) if records_by_term.get("1st Term") else {}
    m2 = as_dict(records_by_term["2nd Term"]["marks_json"]) if records_by_term.get("2nd Term") else {}
    m3 = as_dict(records_by_term["Term 3"]["marks_json"]) if records_by_term.get("Term 3") else {}

    rows = []
    sum_t1 = 0
    sum_t2 = 0
    sum_t3 = 0

    for code, name in class_subjects:
        if code in m1:
            u1, tm1 = subject_parts(m1, code, has_ut=has_ut, max_single=t1_max)
            v1 = (u1 or 0) + (tm1 or 0) if has_ut else (tm1 or 0)
            s1 = str(v1)
        else:
            v1 = 0
            s1 = "—"

        if code in m2:
            u2, tm2 = subject_parts(m2, code, has_ut=has_ut, max_single=t2_max)
            v2 = (u2 or 0) + (tm2 or 0) if has_ut else (tm2 or 0)
            s2 = str(v2)
        else:
            v2 = 0
            s2 = "—"

        if code in m3:
            u3, tm3 = subject_parts(m3, code, has_ut=has_ut, max_single=t3_max)
            v3 = (u3 or 0) + (tm3 or 0) if has_ut else (tm3 or 0)
            s3 = str(v3)
        else:
            v3 = 0
            s3 = "—"

        sum_t1 += v1
        sum_t2 += v2
        sum_t3 += v3

        if code in m1 or code in m2 or code in m3:
            avg_dec = (Decimal(v1 + v2 + v3) / Decimal(3)).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)
            avg_str = fmt_dec(avg_dec)
        else:
            avg_str = "—"

        rows.append(
            {
                "name": name,
                "t1": s1,
                "t2": s2,
                "t3": s3,
                "avg": avg_str,
            }
        )

    n_subj = len(class_subjects)
    out_t1 = t1_max * n_subj
    out_t2 = t2_max * n_subj
    out_t3 = t3_max * n_subj

    grand_obt = sum_t1 + sum_t2 + sum_t3
    grand_out = out_t1 + out_t2 + out_t3

    avg_sum_dec = (Decimal(grand_obt) / Decimal(3)).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)
    avg_out_dec = (Decimal(grand_out) / Decimal(3)).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)
    total_avg_str = f"{fmt_dec(avg_sum_dec)}/{fmt_dec(avg_out_dec)}"

    percentage = percentage_of(grand_obt, grand_out)
    result = result_label(percentage)

    latest_rec = (
        records_by_term.get("Term 3")
        or records_by_term.get("2nd Term")
        or records_by_term.get("1st Term")
    )
    co = as_dict(latest_rec["co_scholastic_json"]) if latest_rec else {}
    co_rows = []
    for area in grading_areas:
        grade = show_text(co.get(area)) or "—"
        co_rows.append({"area": area, "grade": grade, "css": CSS_BY_GRADE.get(grade, "")})

    remark = ""
    for t_name in ("Term 3", "2nd Term", "1st Term"):
        rec = records_by_term.get(t_name)
        if rec and show_text(rec.get("teacher_remark")):
            remark = show_text(rec.get("teacher_remark"))
            break

    return {
        "is_final": True,
        "chart": chart,
        "term": "Final Term",
        "has_ut": False,
        "t1_max": t1_max,
        "t2_max": t2_max,
        "t3_max": t3_max,
        "grading_title": cfg["grading_title"],
        "full_name": show_text(student.get("full_name")),
        "father_name": show_text(student.get("father_name")),
        "mother_name": show_text(student.get("mother_name")),
        "sr_no": show_text(student.get("sr_no")),
        "roll_no": show_text(student.get("roll_no")),
        "mobile_no": show_text(student.get("mobile_no")),
        "dob": fmt_date(student.get("dob")),
        "class_name": class_name,
        "pen": show_text(student.get("pen")),
        "rows": rows,
        "total_t1": f"{sum_t1}/{out_t1}",
        "total_t2": f"{sum_t2}/{out_t2}",
        "total_t3": f"{sum_t3}/{out_t3}",
        "total_avg": total_avg_str,
        "co_scholastic": co_rows,
        "total_display": total_avg_str,
        "percentage": f"{percentage:.2f}%",
        "result": result,
        "result_css": "pass" if result == "PASSED" else "fail",
        "rank": f"{rank}/{class_size}",
        "result_date": fmt_date(latest_rec.get("result_date")) if latest_rec else "",
        "remark": remark or "—",
    }


def cards_from_data(payload: dict, on_progress=None) -> list[dict]:
    students = payload["students"]
    cards = []
    total = len(students)
    selected_term = payload["term"]
    for index, student in enumerate(students, start=1):
        class_name = student["class_name"]
        cfg = class_config(class_name)
        class_subjects = cfg["subjects"]
        has_ut = cfg["has_ut"]
        record_map = payload["record_map"]

        term_series: list[tuple[str, list[int]]] = []
        if has_ut:
            for t_name in TERMS:
                rec = record_map.get((student["id"], t_name))
                if rec or t_name == selected_term or selected_term == "Final Term":
                    scores = (
                        subject_score_list(rec["marks_json"], class_subjects, has_ut=True, max_single=100)
                        if rec
                        else [0] * len(class_subjects)
                    )
                    term_series.append((t_name, scores))
            y_max = 100
        else:
            y_max = 100 if selected_term == "Final Term" else term_max_marks(class_name, selected_term)
            for t_name in TERMS:
                rec = record_map.get((student["id"], t_name))
                if rec or t_name == selected_term or selected_term == "Final Term":
                    t_max = term_max_marks(class_name, t_name)
                    raw_scores = (
                        subject_score_list(rec["marks_json"], class_subjects, has_ut=False, max_single=t_max)
                        if rec
                        else [0] * len(class_subjects)
                    )
                    if selected_term != "Final Term" and t_max != y_max and t_max > 0:
                        scaled = [int(round(s * y_max / t_max)) for s in raw_scores]
                    else:
                        scaled = raw_scores
                    term_series.append((t_name, scaled))

        codes = [code for code, _name in class_subjects]
        chart = chart_base64(term_series, codes, y_max=y_max)
        rank = payload["rank_map"][student["id"]]
        class_size = payload["size_map"][class_name]

        if selected_term == "Final Term":
            recs = {t_name: record_map.get((student["id"], t_name)) for t_name in TERMS}
            cards.append(make_final_card(student, recs, chart, rank, class_size))
        else:
            current = record_map.get((student["id"], selected_term))
            cards.append(make_card(student, current, chart, rank, class_size, selected_term))

        if on_progress:
            on_progress(index, total)
    return cards


def grade_scale_rows() -> list[dict]:
    return [
        {"range": band_range, "grade": label, "css": css}
        for _minimum, label, band_range, css in GRADE_BANDS
    ]


@st.cache_data(show_spinner=False)
def monogram_base64() -> str:
    from PIL import Image, ImageChops

    for filename in ("school_logo.png", "school_logo.png.png"):
        logo_path = ROOT / filename
        if logo_path.is_file():
            break
    else:
        return ""

    img = Image.open(logo_path).convert("RGBA")
    width, height = img.size
    emblem = img.crop((0, 0, int(width * 0.285), height))
    bg = Image.new("RGBA", emblem.size, (255, 255, 255, 255))
    diff = ImageChops.difference(emblem.convert("RGB"), bg.convert("RGB"))
    bbox = diff.getbbox()
    if bbox:
        emblem = emblem.crop(bbox)
    buffer = io.BytesIO()
    emblem.save(buffer, format="PNG")
    return base64.b64encode(buffer.getvalue()).decode("ascii")


@st.cache_data(show_spinner=False)
def principal_sig_base64() -> str:
    from PIL import Image, ImageChops

    for filename in (
        "principal_signature.png",
        "principal_signature.png.png",
        "principal_signature.jpg",
        "principal_signature.jpeg",
    ):
        sig_path = ROOT / filename
        if sig_path.is_file():
            break
    else:
        return ""

    img = Image.open(sig_path).convert("RGBA")
    bg = Image.new("RGBA", img.size, (255, 255, 255, 255))
    diff = ImageChops.difference(img.convert("RGB"), bg.convert("RGB"))
    bbox = diff.getbbox()
    if bbox:
        img = img.crop(bbox)

    pixels = [
        (r, g, b, 0) if (r > 235 and g > 235 and b > 235) else (r, g, b, a)
        for (r, g, b, a) in img.getdata()
    ]
    img.putdata(pixels)

    buffer = io.BytesIO()
    img.save(buffer, format="PNG")
    return base64.b64encode(buffer.getvalue()).decode("ascii")


def render_html(cards: list[dict]) -> str:
    env = Environment(
        loader=FileSystemLoader(ROOT),
        autoescape=select_autoescape(["html", "xml"]),
    )
    template = env.get_template(TEMPLATE_NAME)
    return template.render(
        cards=cards,
        grade_scale=grade_scale_rows(),
        logo_b64=monogram_base64(),
        principal_sig_b64=principal_sig_base64(),
    )


def configure_weasyprint_dlls() -> None:
    if os.environ.get("WEASYPRINT_DLL_DIRECTORIES"):
        return
    candidates = [
        r"C:\msys64\ucrt64\bin",
        r"C:\msys64\mingw64\bin",
        r"C:\Program Files\GTK3-Runtime Win64\bin",
    ]
    existing = [path for path in candidates if os.path.isdir(path)]
    if existing:
        os.environ["WEASYPRINT_DLL_DIRECTORIES"] = os.pathsep.join(existing)


def html_to_pdf(html: str) -> bytes:
    configure_weasyprint_dlls()
    try:
        from weasyprint import HTML
    except Exception as exc:
        raise RuntimeError(
            "WeasyPrint could not load its PDF libraries. On Windows, install MSYS2, "
            "then in the UCRT64 shell run: pacman -S mingw-w64-ucrt-x86_64-pango. "
            "Set WEASYPRINT_DLL_DIRECTORIES to C:\\msys64\\ucrt64\\bin and start Streamlit again. "
            f"Original error: {exc}"
        ) from exc
    return HTML(string=html, base_url=str(ROOT)).write_pdf()


def build_pdf(students: list[dict], term: str, on_progress=None) -> bytes:
    with db() as conn:
        payload = collect_print_data(conn, students, term)
    cards = cards_from_data(payload, on_progress=on_progress)
    return html_to_pdf(render_html(cards))


def safe_filename(value: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9._-]+", "_", value).strip("._")
    return cleaned or "report"


def normalize_header(value) -> str:
    text_value = str(value).strip().lower().replace("'", "").replace(".", "")
    text_value = re.sub(r"[^a-z0-9]+", "_", text_value).strip("_")
    return HEADER_ALIASES.get(text_value, text_value)


def normalize_class_name(value, known: set[str]) -> str | None:
    text_value = " ".join(str(value or "").replace("–", "-").replace("—", "-").split())
    if not text_value:
        return None
    if text_value in known:
        return text_value
    folded = " ".join(re.sub(r"\s*-\s*", " - ", text_value).split())
    lookup = {name.lower(): name for name in known}
    return lookup.get(folded.lower())


def duplicate_key(class_name: str, full_name: str, roll_no: str | None) -> tuple[str, str, str]:
    return (class_name, full_name.strip().lower(), (roll_no or "").strip().lower())


def read_uploaded_table(uploaded) -> pd.DataFrame:
    name = uploaded.name.lower()
    if name.endswith(".csv"):
        return pd.read_csv(uploaded, dtype=str, keep_default_na=False, encoding="utf-8-sig")
    if name.endswith(".xlsx"):
        try:
            return pd.read_excel(uploaded, dtype=str)
        except ImportError as exc:
            raise ValueError("Excel uploads need openpyxl. Install it with pip install openpyxl.") from exc
    raise ValueError("Upload a .csv or .xlsx file.")


def prepare_upload_rows(frame: pd.DataFrame, allowed: set[str]) -> tuple[list[dict], list[str]]:
    if frame.empty:
        raise ValueError("The file has no data rows.")
    renamed = [normalize_header(column) for column in frame.columns]
    if len(renamed) != len(set(renamed)):
        raise ValueError("Two columns in the file map to the same field.")
    working = frame.copy()
    working.columns = renamed
    missing = [column for column in ("full_name", "class_name") if column not in working.columns]
    if missing:
        raise ValueError(
            "The file is missing required columns: "
            + ", ".join(missing)
            + ". Required columns are full_name and class_name."
        )
    for column in ("sr_no", "roll_no", "pen", "gender", "father_name", "mother_name", "mobile_no", "dob"):
        if column not in working.columns:
            working[column] = ""

    rows: list[dict] = []
    errors: list[str] = []
    seen: set[tuple[str, str, str]] = set()
    for offset, raw in working.iterrows():
        line_no = int(offset) + 2
        full_name = none_if_blank(raw.get("full_name"))
        class_name = normalize_class_name(raw.get("class_name"), allowed)
        if not full_name:
            errors.append(f"Row {line_no}: full name is required.")
            continue
        if class_name is None:
            errors.append(f"Row {line_no}: class '{raw.get('class_name')}' is not available to you.")
            continue
        try:
            dob = parse_dob(raw.get("dob"))
        except ValueError as exc:
            errors.append(f"Row {line_no}: {exc}.")
            continue
        gender = normalize_gender(raw.get("gender"))
        if gender not in (None, "Boy", "Girl"):
            errors.append(f"Row {line_no}: gender must be Boy or Girl.")
            continue
        roll_no = none_if_blank(raw.get("roll_no"))
        key = duplicate_key(class_name, full_name, roll_no)
        if key in seen:
            errors.append(f"Row {line_no}: duplicate of an earlier row in this file.")
            continue
        seen.add(key)
        rows.append(
            {
                "sr_no": none_if_blank(raw.get("sr_no")),
                "roll_no": roll_no,
                "pen": none_if_blank(raw.get("pen")),
                "full_name": full_name,
                "gender": gender,
                "father_name": none_if_blank(raw.get("father_name")),
                "mother_name": none_if_blank(raw.get("mother_name")),
                "mobile_no": none_if_blank(raw.get("mobile_no")),
                "dob": dob,
                "class_name": class_name,
            }
        )
    return rows, errors


def existing_student_keys(conn, class_names: list[str]) -> set[tuple[str, str, str]]:
    if not class_names:
        return set()
    statement = text(
        """
        SELECT class_name, full_name, roll_no
        FROM students
        WHERE class_name IN :class_names
        """
    ).bindparams(bindparam("class_names", expanding=True))
    keys = set()
    for row in conn.execute(statement, {"class_names": class_names}).mappings():
        keys.add(duplicate_key(row["class_name"], row["full_name"], row["roll_no"]))
    return keys


def insert_students(rows: list[dict], *, update_existing: bool = False) -> tuple[int, int, list[str]]:
    if not rows:
        return 0, 0, []
    inserted: list[dict] = []
    updated: list[dict] = []
    skipped: list[str] = []
    with db() as conn:
        known = existing_student_keys(conn, sorted({row["class_name"] for row in rows}))
        for row in rows:
            clean_row = {
                **row,
                "gender": normalize_gender(row.get("gender")),
            }
            key = duplicate_key(row["class_name"], row["full_name"], row["roll_no"])
            if key in known:
                if update_existing:
                    updated.append(clean_row)
                else:
                    skipped.append(
                        f"{row['full_name']} ({row['class_name']}) is already on the register and was skipped."
                    )
                continue
            known.add(key)
            inserted.append(clean_row)
        if inserted:
            conn.execute(
                text(
                    """
                    INSERT INTO students (
                        sr_no, roll_no, pen, full_name, gender, father_name,
                        mother_name, mobile_no, dob, class_name
                    ) VALUES (
                        :sr_no, :roll_no, :pen, :full_name, :gender, :father_name,
                        :mother_name, :mobile_no, :dob, :class_name
                    )
                    """
                ),
                inserted,
            )
        if updated:
            conn.execute(
                text(
                    """
                    UPDATE students
                    SET sr_no = COALESCE(:sr_no, sr_no),
                        pen = COALESCE(:pen, pen),
                        gender = COALESCE(:gender, gender),
                        father_name = COALESCE(:father_name, father_name),
                        mother_name = COALESCE(:mother_name, mother_name),
                        mobile_no = COALESCE(:mobile_no, mobile_no),
                        dob = COALESCE(:dob, dob)
                    WHERE class_name = :class_name
                      AND lower(btrim(full_name)) = lower(btrim(:full_name))
                      AND lower(btrim(coalesce(roll_no, ''))) = lower(btrim(coalesce(:roll_no, '')))
                    """
                ),
                updated,
            )
    if inserted or updated:
        st.cache_data.clear()
    return len(inserted), len(updated), skipped


def save_term_record(
    student_id: int,
    term: str,
    marks: dict,
    co_scholastic: dict,
    remark: str,
    result_date: date,
    *,
    subjects: tuple[tuple[str, str], ...],
    grading_areas: tuple[str, ...],
    has_ut: bool = True,
    max_single: int = 100,
) -> None:
    cleaned_marks = {}
    for code, _name in subjects:
        part = marks.get(code) or {}
        if has_ut:
            ut = clamp_mark(part.get("ut1"), MAX_UT)
            term_mark = clamp_mark(part.get("term"), MAX_TERM)
            cleaned_marks[code] = {
                "ut1": 0 if ut is None else ut,
                "term": 0 if term_mark is None else term_mark,
            }
        else:
            term_mark = clamp_mark(part.get("term"), max_single)
            cleaned_marks[code] = {
                "ut1": 0,
                "term": 0 if term_mark is None else term_mark,
            }
    cleaned_co = {}
    for area in grading_areas:
        grade = show_text(co_scholastic.get(area))
        cleaned_co[area] = grade if grade in GRADE_LETTERS else ""
    legacy_names = [alias for alias in LEGACY_TERM_ALIASES.get(term, (term,)) if alias != term]
    with db() as conn:
        if legacy_names:
            conn.execute(
                text(
                    """
                    DELETE FROM term_records
                    WHERE student_id = :student_id AND term IN :legacy_terms
                    """
                ).bindparams(bindparam("legacy_terms", expanding=True)),
                {"student_id": student_id, "legacy_terms": legacy_names},
            )
        conn.execute(
            text(
                """
                INSERT INTO term_records (
                    student_id, term, marks_json, co_scholastic_json, teacher_remark, result_date
                ) VALUES (
                    :student_id, :term, CAST(:marks AS JSONB), CAST(:co_scholastic AS JSONB),
                    :teacher_remark, :result_date
                )
                ON CONFLICT (student_id, term) DO UPDATE SET
                    marks_json = EXCLUDED.marks_json,
                    co_scholastic_json = EXCLUDED.co_scholastic_json,
                    teacher_remark = EXCLUDED.teacher_remark,
                    result_date = EXCLUDED.result_date
                """
            ),
            {
                "student_id": student_id,
                "term": term,
                "marks": json.dumps(cleaned_marks),
                "co_scholastic": json.dumps(cleaned_co),
                "teacher_remark": remark.strip()[:REMARK_LIMIT],
                "result_date": result_date,
            },
        )
    st.cache_data.clear()


def student_choices(students: list[dict]) -> list[tuple[str, dict]]:
    counts: dict[str, int] = defaultdict(int)
    bases = []
    for student in students:
        base = f"{student['roll_no'] or '—'} — {student['full_name']}"
        counts[base] += 1
        bases.append(base)
    choices = []
    for student, base in zip(students, bases):
        label = base if counts[base] == 1 else f"{base} (#{student['id']})"
        choices.append((label, student))
    return choices


def render_setup_help() -> None:
    st.title("MODEL PUBLIC SCHOOL")
    st.subheader("Database connection required")
    st.markdown(
        """
1. Open `.streamlit/secrets.toml`.
2. Set `DATABASE_URL` to the Supabase **direct** Postgres URI (port 5432), including `?sslmode=require`.
3. Run `schema.sql` in the Supabase SQL editor.
4. Start the app again with `streamlit run app.py`.
        """
    )


def render_login() -> None:
    st.title("MODEL PUBLIC SCHOOL")
    st.subheader("Report Card Portal")
    with st.form("login"):
        username = st.text_input("Username")
        password = st.text_input("Password", type="password")
        submitted = st.form_submit_button("Sign in", type="primary")
    if not submitted:
        return
    attempts = int(st.session_state.get("login_attempts", 0))
    if attempts >= 8:
        st.error("Too many sign-in attempts. Reload the page and try again.")
        return
    try:
        user = authenticate(username, password)
    except Exception as exc:
        st.error(f"Could not sign in. {public_db_error(exc)}")
        return
    if user is None:
        st.session_state["login_attempts"] = attempts + 1
        st.error("Incorrect username or password.")
        return
    st.session_state["user"] = user
    st.session_state["login_attempts"] = 0
    st.rerun()


def render_password_change(user: dict) -> None:
    with st.expander("Change password"):
        current = st.text_input("Current password", type="password", key="pw_current")
        new_password = st.text_input("New password", type="password", key="pw_new")
        confirm = st.text_input("Confirm new password", type="password", key="pw_confirm")
        if not st.button("Update password"):
            return
        if len(new_password) < 8:
            st.error("Use at least 8 characters.")
            return
        if new_password != confirm:
            st.error("The new passwords do not match.")
            return
        with db() as conn:
            row = conn.execute(
                text("SELECT password_hash FROM teachers WHERE id = :id"),
                {"id": user["id"]},
            ).mappings().first()
            if row is None or not verify_password(current, row["password_hash"]):
                st.error("The current password is incorrect.")
                return
            conn.execute(
                text("UPDATE teachers SET password_hash = :password_hash WHERE id = :id"),
                {"id": user["id"], "password_hash": hash_password(new_password)},
            )
        st.success("Password updated.")


def render_add_teacher() -> None:
    with st.expander("Manage class teachers"):
        existing_teachers = _cached_teachers_list()
        classes = _cached_all_class_names()

        if existing_teachers:
            st.caption("Current accounts")
            st.dataframe(
                pd.DataFrame(
                    [
                        {
                            "Username": row["username"],
                            "Full Name": row["full_name"],
                            "Role": row["role"].capitalize(),
                            "Assigned Class": row["assigned_class"],
                        }
                        for row in existing_teachers
                    ]
                ),
                hide_index=True,
                use_container_width=True,
            )

        st.markdown("**Add new class teacher**")
        username = st.text_input("Teacher username", key="new_teacher_username")
        full_name = st.text_input("Teacher full name", key="new_teacher_name")
        password = st.text_input("Temporary password", type="password", key="new_teacher_password")
        if not classes:
            st.info("Add classes before creating a teacher.")
            return
        assigned = st.selectbox("Assigned class", classes, key="new_teacher_class")
        if st.button("Create teacher", key="create_teacher_btn"):
            clean_username = username.strip().lower()
            if not re.fullmatch(r"[a-z0-9._-]{3,40}", clean_username):
                st.error("Username must be 3–40 characters: letters, numbers, dots, underscores, or hyphens.")
                return
            if not full_name.strip():
                st.error("Enter the teacher's name.")
                return
            if len(password) < 8:
                st.error("Use at least 8 characters for the temporary password.")
                return
            try:
                with db() as conn:
                    conn.execute(
                        text(
                            """
                            INSERT INTO teachers (username, password_hash, full_name, role, assigned_class)
                            VALUES (:username, :password_hash, :full_name, 'teacher', :assigned_class)
                            """
                        ),
                        {
                            "username": clean_username,
                            "password_hash": hash_password(password),
                            "full_name": full_name.strip(),
                            "assigned_class": assigned,
                        },
                    )
            except Exception as exc:
                message = public_db_error(exc)
                if "teachers_username_key" in message or "duplicate key" in message.lower():
                    st.error("That username is already in use.")
                else:
                    st.error(f"Could not create the teacher. {message}")
                return
            st.cache_data.clear()
            st.success(f"Teacher '{clean_username}' can now sign in for {assigned}.")
            st.rerun()

        teacher_accounts = [row for row in existing_teachers if row["role"] == "teacher"]
        if teacher_accounts:
            st.divider()
            st.markdown("**Edit or remove class teacher**")
            teacher_map = {
                f"{row['full_name']} (@{row['username']} — {row['assigned_class']})": row
                for row in teacher_accounts
            }
            selected_label = st.selectbox(
                "Select teacher to edit",
                list(teacher_map.keys()),
                key="select_edit_teacher",
            )
            selected_teacher = teacher_map[selected_label]
            old_username = selected_teacher["username"]

            edit_username = st.text_input(
                "Username",
                value=old_username,
                key=f"edit_teacher_username_{old_username}",
            )
            edit_full_name = st.text_input(
                "Full name",
                value=selected_teacher["full_name"],
                key=f"edit_teacher_name_{old_username}",
            )
            default_class_idx = (
                classes.index(selected_teacher["assigned_class"])
                if selected_teacher["assigned_class"] in classes
                else 0
            )
            edit_assigned = st.selectbox(
                "Assigned class",
                classes,
                index=default_class_idx,
                key=f"edit_teacher_class_{old_username}",
            )
            edit_password = st.text_input(
                "New password (leave blank to keep current password)",
                type="password",
                key=f"edit_teacher_password_{old_username}",
            )

            col_save, col_del = st.columns(2)
            with col_save:
                if st.button("Save changes", key=f"save_teacher_btn_{old_username}", use_container_width=True):
                    clean_edit_username = edit_username.strip().lower()
                    if not re.fullmatch(r"[a-z0-9._-]{3,40}", clean_edit_username):
                        st.error("Username must be 3–40 characters: letters, numbers, dots, underscores, or hyphens.")
                        return
                    if not edit_full_name.strip():
                        st.error("Enter the teacher's name.")
                        return
                    if edit_password and len(edit_password) < 8:
                        st.error("Use at least 8 characters for the new password.")
                        return
                    try:
                        with db() as conn:
                            if edit_password:
                                conn.execute(
                                    text(
                                        """
                                        UPDATE teachers
                                        SET username = :new_username,
                                            full_name = :full_name,
                                            assigned_class = :assigned_class,
                                            password_hash = :password_hash
                                        WHERE username = :old_username AND role = 'teacher'
                                        """
                                    ),
                                    {
                                        "new_username": clean_edit_username,
                                        "full_name": edit_full_name.strip(),
                                        "assigned_class": edit_assigned,
                                        "password_hash": hash_password(edit_password),
                                        "old_username": old_username,
                                    },
                                )
                            else:
                                conn.execute(
                                    text(
                                        """
                                        UPDATE teachers
                                        SET username = :new_username,
                                            full_name = :full_name,
                                            assigned_class = :assigned_class
                                        WHERE username = :old_username AND role = 'teacher'
                                        """
                                    ),
                                    {
                                        "new_username": clean_edit_username,
                                        "full_name": edit_full_name.strip(),
                                        "assigned_class": edit_assigned,
                                        "old_username": old_username,
                                    },
                                )
                    except Exception as exc:
                        message = public_db_error(exc)
                        if "teachers_username_key" in message or "duplicate key" in message.lower():
                            st.error("That username is already in use.")
                        else:
                            st.error(f"Could not update the teacher. {message}")
                        return
                    st.cache_data.clear()
                    st.success(f"Updated '{clean_edit_username}' ({edit_assigned}).")
                    st.rerun()

            with col_del:
                if st.button("Delete teacher", key=f"delete_teacher_btn_{old_username}", use_container_width=True):
                    try:
                        with db() as conn:
                            conn.execute(
                                text("DELETE FROM teachers WHERE username = :username AND role = 'teacher'"),
                                {"username": old_username},
                            )
                    except Exception as exc:
                        st.error(f"Could not delete the teacher. {public_db_error(exc)}")
                        return
                    st.cache_data.clear()
                    st.success(f"Removed teacher '{old_username}'.")
                    st.rerun()


def render_sidebar(user: dict) -> None:
    with st.sidebar:
        st.markdown("**MODEL PUBLIC SCHOOL**")
        st.write(user["full_name"])
        if user["role"] == "admin":
            st.caption("Administrator · all classes")
        else:
            st.caption(f"Class teacher · {user['assigned_class']}")
        render_password_change(user)
        if user["role"] == "admin":
            render_add_teacher()
        if st.button("Sign out"):
            st.session_state.clear()
            st.rerun()


def render_student_form(user: dict, classes: list[str]) -> None:
    st.subheader("Add a student")
    if user["role"] == "admin":
        class_name = st.selectbox("Class", classes, key="add_student_class")
    else:
        class_name = user["assigned_class"]
        st.caption(f"Class: {class_name}")
    with st.form("add_student", clear_on_submit=True):
        left, right = st.columns(2)
        full_name = left.text_input("Full name")
        gender = right.selectbox("Gender", GENDER_OPTIONS, key="add_student_gender")
        father_name = left.text_input("Father's name")
        mother_name = right.text_input("Mother's name")
        sr_no = left.text_input("SR No")
        roll_no = right.text_input("Roll No.")
        pen = left.text_input("PEN")
        mobile_no = right.text_input("Mobile No")
        dob_text = left.text_input("DOB (DD-MM-YYYY)")
        submitted = st.form_submit_button("Add student", type="primary")
    if not submitted:
        return
    if not full_name.strip():
        st.error("Full name is required.")
        return
    if class_name not in classes:
        st.error("You cannot add a student to that class.")
        return
    try:
        dob = parse_dob(dob_text)
    except ValueError as exc:
        st.error(str(exc).capitalize() + ".")
        return
    try:
        inserted, _updated, skipped = insert_students(
            [
                {
                    "sr_no": none_if_blank(sr_no),
                    "roll_no": none_if_blank(roll_no),
                    "pen": none_if_blank(pen),
                    "full_name": full_name.strip(),
                    "gender": none_if_blank(gender),
                    "father_name": none_if_blank(father_name),
                    "mother_name": none_if_blank(mother_name),
                    "mobile_no": none_if_blank(mobile_no),
                    "dob": dob,
                    "class_name": class_name,
                }
            ]
        )
    except Exception as exc:
        st.error(f"Could not add the student. {public_db_error(exc)}")
        return
    if inserted:
        st.success(f"Added {full_name.strip()} to {class_name}.")
    elif skipped:
        st.warning(skipped[0])


def render_bulk_upload(user: dict, classes: list[str]) -> None:
    st.subheader("Bulk upload")
    st.caption(
        "Columns: sr_no, roll_no, pen, full_name, gender (Boy/Girl), father_name, mother_name, "
        "mobile_no, dob (DD-MM-YYYY), class_name. full_name and class_name are required."
    )
    current_students = (
        _cached_students_query(None, None, True)
        if user["role"] == "admin"
        else _cached_students_query(classes[0], None, False)
    )
    export_df = pd.DataFrame(
        [
            {
                "sr_no": show_text(s["sr_no"]),
                "roll_no": show_text(s["roll_no"]),
                "pen": show_text(s["pen"]),
                "full_name": s["full_name"],
                "gender": show_text(s.get("gender")),
                "father_name": show_text(s["father_name"]),
                "mother_name": show_text(s["mother_name"]),
                "mobile_no": show_text(s["mobile_no"]),
                "dob": fmt_date(s["dob"]),
                "class_name": s["class_name"],
            }
            for s in current_students
        ]
    )
    col_t1, col_t2 = st.columns(2)
    with col_t1:
        st.download_button(
            "Download blank CSV template",
            data=CSV_TEMPLATE,
            file_name="students_template.csv",
            mime="text/csv",
            use_container_width=True,
        )
    with col_t2:
        st.download_button(
            f"Download current register ({len(current_students)} students)",
            data=export_df.to_csv(index=False) if not export_df.empty else CSV_TEMPLATE,
            file_name="mps_current_students.csv",
            mime="text/csv",
            use_container_width=True,
        )

    uploaded = st.file_uploader("CSV or Excel file", type=["csv", "xlsx"])
    update_existing = st.checkbox(
        "Update existing matching students (fills in gender and other non-blank columns without duplicating)",
        key="bulk_update_existing",
    )
    if uploaded is None or not st.button("Import students", type="primary"):
        return
    try:
        frame = read_uploaded_table(uploaded)
        rows, errors = prepare_upload_rows(frame, set(classes))
        inserted, updated, skipped = insert_students(rows, update_existing=update_existing)
    except Exception as exc:
        st.error(f"Could not import the file. {public_db_error(exc)}")
        return
    if inserted:
        st.success(f"Added {inserted} new student(s).")
    if updated:
        st.success(f"Updated {updated} existing student(s).")
    if not inserted and not updated and not errors and not skipped:
        st.info("Nothing was imported.")
    notes = errors + skipped
    if notes:
        st.warning(f"{len(notes)} row(s) were skipped.")
        st.dataframe(pd.DataFrame({"Issue": notes}), hide_index=True, use_container_width=True)


def render_student_table(user: dict, classes: list[str]) -> None:
    st.subheader("Register")
    selected = classes[0]
    if user["role"] == "admin":
        selected = st.selectbox("Show class", ["All classes", *classes], key="register_class")
    search = st.text_input("Search by name", key="student_search")
    if selected == "All classes":
        students = _cached_students_query(None, None, True)
    else:
        students = _cached_students_query(selected, None, False)
    if search.strip():
        needle = search.strip().lower()
        students = [student for student in students if needle in student["full_name"].lower()]
    if not students:
        st.info("No students to show yet.")
        return
    frame = pd.DataFrame(
        [
            {
                "SR NO": show_text(student["sr_no"]),
                "Roll No.": show_text(student["roll_no"]),
                "PEN": show_text(student["pen"]),
                "Name": student["full_name"],
                "Gender": show_text(student.get("gender")),
                "Father's Name": show_text(student["father_name"]),
                "Mother's Name": show_text(student["mother_name"]),
                "Mobile No": show_text(student["mobile_no"]),
                "DOB": fmt_date(student["dob"]),
                "Class": student["class_name"],
            }
            for student in students
        ]
    )
    st.dataframe(frame, hide_index=True, use_container_width=True)
    render_edit_student(user, classes)
    render_delete_student(user, classes)


def render_edit_student(user: dict, classes: list[str]) -> None:
    with st.expander("Edit student details"):
        class_name = classes[0] if user["role"] != "admin" else st.selectbox(
            "Class to edit", classes, key="edit_class"
        )
        students = _cached_students_query(class_name, None, False)
        if not students:
            st.info("This class has no students.")
            return
        choices = student_choices(students)
        labels = [label for label, _student in choices]
        selected_label = st.selectbox("Student", labels, key="edit_student")
        student = dict(choices[labels.index(selected_label)][1])
        current_gender = normalize_gender(student.get("gender")) or ""
        gender_idx = GENDER_OPTIONS.index(current_gender) if current_gender in GENDER_OPTIONS else 0
        with st.form(f"edit_student_{student['id']}"):
            left, right = st.columns(2)
            full_name = left.text_input("Full name", value=show_text(student["full_name"]))
            gender = right.selectbox("Gender", GENDER_OPTIONS, index=gender_idx)
            father_name = left.text_input("Father's name", value=show_text(student["father_name"]))
            mother_name = right.text_input("Mother's name", value=show_text(student["mother_name"]))
            sr_no = left.text_input("SR No", value=show_text(student["sr_no"]))
            roll_no = right.text_input("Roll No.", value=show_text(student["roll_no"]))
            pen = left.text_input("PEN", value=show_text(student["pen"]))
            mobile_no = right.text_input("Mobile No", value=show_text(student["mobile_no"]))
            dob_text = left.text_input("DOB (DD-MM-YYYY)", value=fmt_date(student["dob"]))
            if user["role"] == "admin":
                new_class = right.selectbox(
                    "Class",
                    classes,
                    index=classes.index(student["class_name"]),
                )
            else:
                new_class = student["class_name"]
            submitted = st.form_submit_button("Save details")
        if not submitted:
            return
        if not full_name.strip():
            st.error("Full name is required.")
            return
        try:
            dob = parse_dob(dob_text)
        except ValueError as exc:
            st.error(str(exc).capitalize() + ".")
            return
        with db() as conn:
            result = conn.execute(
                text(
                    """
                    UPDATE students
                    SET sr_no = :sr_no,
                        roll_no = :roll_no,
                        pen = :pen,
                        full_name = :full_name,
                        gender = :gender,
                        father_name = :father_name,
                        mother_name = :mother_name,
                        mobile_no = :mobile_no,
                        dob = :dob,
                        class_name = :class_name
                    WHERE id = :id
                      AND (:is_admin OR class_name = :assigned)
                    """
                ),
                {
                    "id": student["id"],
                    "sr_no": none_if_blank(sr_no),
                    "roll_no": none_if_blank(roll_no),
                    "pen": none_if_blank(pen),
                    "full_name": full_name.strip(),
                    "gender": none_if_blank(gender),
                    "father_name": none_if_blank(father_name),
                    "mother_name": none_if_blank(mother_name),
                    "mobile_no": none_if_blank(mobile_no),
                    "dob": dob,
                    "class_name": new_class,
                    "is_admin": user["role"] == "admin",
                    "assigned": user["assigned_class"],
                },
            )
        if result.rowcount != 1:
            st.error("The student could not be updated.")
            return
        st.cache_data.clear()
        st.success("Student details saved.")


def render_delete_student(user: dict, classes: list[str]) -> None:
    with st.expander("Remove a student"):
        class_name = classes[0] if user["role"] != "admin" else st.selectbox(
            "Class to remove from", classes, key="delete_class"
        )
        students = _cached_students_query(class_name, None, False)
        if not students:
            st.info("This class has no students.")
            return
        choices = student_choices(students)
        labels = [label for label, _student in choices]
        selected_label = st.selectbox("Student to remove", labels, key="delete_student")
        student = choices[labels.index(selected_label)][1]
        confirm = st.checkbox(
            "I understand this also deletes the student's term marks.",
            key="delete_confirm",
        )
        if not st.button("Delete student"):
            return
        if not confirm:
            st.error("Confirm the deletion first.")
            return
        with db() as conn:
            result = conn.execute(
                text(
                    """
                    DELETE FROM students
                    WHERE id = :id
                      AND (:is_admin OR class_name = :assigned)
                    """
                ),
                {
                    "id": student["id"],
                    "is_admin": user["role"] == "admin",
                    "assigned": user["assigned_class"],
                },
            )
        if result.rowcount != 1:
            st.error("The student could not be deleted.")
            return
        st.cache_data.clear()
        st.success(f"Removed {student['full_name']}.")


def compute_alphabetical_rolls(
    students: list[dict],
    classes: list[str],
    *,
    zero_pad: bool = False,
) -> list[dict]:
    plan: list[dict] = []
    for cls in classes:
        cls_students = sorted(
            [s for s in students if s["class_name"] == cls],
            key=lambda s: (show_text(s["full_name"]).lower(), s["id"]),
        )
        width = max(2, len(str(len(cls_students)))) if zero_pad else 1
        for idx, stu in enumerate(cls_students, start=1):
            new_roll = str(idx).zfill(width) if zero_pad else str(idx)
            plan.append(
                {
                    "id": stu["id"],
                    "class_name": cls,
                    "full_name": stu["full_name"],
                    "father_name": show_text(stu.get("father_name")),
                    "old_roll": show_text(stu.get("roll_no")) or "—",
                    "new_roll": new_roll,
                }
            )
    return plan


def render_roll_allotment(user: dict, classes: list[str]) -> None:
    st.subheader("Alphabetical Roll Number Allotment")
    st.caption(
        "Automatically arranges students in A–Z alphabetical order within each class "
        "and assigns a fresh sequence of roll numbers (1, 2, 3...) without affecting saved marks."
    )
    col_scope, col_style = st.columns([2, 1])
    with col_scope:
        if user["role"] == "admin":
            scope = st.selectbox(
                "Target class",
                ["All classes", *classes],
                key="roll_allot_scope",
            )
        else:
            scope = classes[0]
            st.caption(f"Target class: **{scope}**")
    with col_style:
        pad_choice = st.selectbox(
            "Roll number format",
            ["1, 2, 3...", "01, 02, 03..."],
            key="roll_allot_format",
        )
    zero_pad = pad_choice.startswith("01")
    target_classes = classes if scope == "All classes" else [scope]

    students = (
        _cached_students_query(None, None, True)
        if scope == "All classes"
        else _cached_students_query(scope, None, False)
    )

    if not students:
        st.info("No students available to allot roll numbers.")
        return

    plan = compute_alphabetical_rolls(students, target_classes, zero_pad=zero_pad)

    with st.expander("Preview alphabetical order & new roll numbers"):
        st.dataframe(
            pd.DataFrame(
                [
                    {
                        "Class": item["class_name"],
                        "Current Roll No.": item["old_roll"],
                        "New Roll No.": item["new_roll"],
                        "Student Name": item["full_name"],
                        "Father's Name": item["father_name"],
                    }
                    for item in plan
                ]
            ),
            hide_index=True,
            use_container_width=True,
        )

    if st.button("Allot Alphabetical Roll Numbers", type="primary", key="apply_roll_allot_btn"):
        try:
            with db() as conn:
                conn.execute(
                    text("UPDATE students SET roll_no = :roll_no WHERE id = :id"),
                    [{"id": item["id"], "roll_no": item["new_roll"]} for item in plan],
                )
        except Exception as exc:
            st.error(f"Could not update roll numbers. {public_db_error(exc)}")
            return
        st.cache_data.clear()
        st.success(
            f"Arranged {len(plan)} student(s) alphabetically and allotted new roll numbers across "
            f"{'all classes' if scope == 'All classes' else scope}."
        )
        st.rerun()


def render_students(user: dict) -> None:
    classes = class_names_for(None, user)
    if not classes:
        st.error("No class is assigned to this account.")
        return
    render_student_form(user, classes)
    st.divider()
    render_bulk_upload(user, classes)
    st.divider()
    render_roll_allotment(user, classes)
    st.divider()
    render_student_table(user, classes)


def render_marks(user: dict) -> None:
    classes = class_names_for(None, user)
    if not classes:
        st.error("No class is assigned to this account.")
        return
    class_name = classes[0] if len(classes) == 1 else st.selectbox("Class", classes, key="marks_class")
    if not can_access_class(user, class_name):
        st.error("You can only enter marks for your assigned class.")
        return
    term = st.radio("Term", TERMS, horizontal=True, key="marks_term")
    students = _cached_students_query(class_name, None, False)
    if not students:
        st.info("Add students in this class before entering marks.")
        return
    choices = student_choices(students)
    labels = [label for label, _student in choices]
    selected_label = st.selectbox("Student", labels, key="marks_student")
    student = choices[labels.index(selected_label)][1]
    record = _cached_single_record(student["id"], term)

    cfg = class_config(class_name)
    class_subjects = cfg["subjects"]
    grading_areas = cfg["grading"]
    has_ut = cfg["has_ut"]
    max_single = term_max_marks(class_name, term)
    obt_out_of = max_single * len(class_subjects)

    saved_marks = as_dict(record["marks_json"]) if record else {}
    saved_co = as_dict(record["co_scholastic_json"]) if record else {}
    if record:
        st.caption(f"Editing saved {term} marks for {student['full_name']}.")
    else:
        st.caption(f"No {term} marks saved yet for {student['full_name']}.")

    entered = {}
    running_total = 0

    if has_ut:
        header = st.columns([3, 1, 1, 1, 1])
        header[0].markdown("**Subjects**")
        header[1].markdown("**U.T. (20)**")
        header[2].markdown("**Term (80)**")
        header[3].markdown("**Marks Obt.**")
        header[4].markdown("**Grade**")
        for code, name in class_subjects:
            saved = saved_marks.get(code) if isinstance(saved_marks.get(code), dict) else {}
            ut_saved = clamp_mark(saved.get("ut1"), MAX_UT) or 0
            term_saved = clamp_mark(saved.get("term"), MAX_TERM) or 0
            columns = st.columns([3, 1, 1, 1, 1])
            columns[0].write(name)
            ut_mark = columns[1].number_input(
                f"{code} unit test",
                min_value=0,
                max_value=MAX_UT,
                value=ut_saved,
                step=1,
                key=f"ut_{student['id']}_{term}_{code}",
                label_visibility="collapsed",
            )
            term_mark = columns[2].number_input(
                f"{code} term",
                min_value=0,
                max_value=MAX_TERM,
                value=term_saved,
                step=1,
                key=f"tm_{student['id']}_{term}_{code}",
                label_visibility="collapsed",
            )
            obtained = int(ut_mark) + int(term_mark)
            running_total += obtained
            grade, _css = grade_meta(obtained, 100)
            columns[3].write(str(obtained))
            columns[4].write(grade)
            entered[code] = {"ut1": int(ut_mark), "term": int(term_mark)}
    else:
        header = st.columns([3, 1, 1, 1])
        header[0].markdown("**Subjects**")
        header[1].markdown("**Max. Marks**")
        header[2].markdown(f"**Marks Obt. ({max_single})**")
        header[3].markdown("**Grade**")
        for code, name in class_subjects:
            saved = saved_marks.get(code) if isinstance(saved_marks.get(code), dict) else {}
            term_saved = clamp_mark(saved.get("term"), max_single) or 0
            columns = st.columns([3, 1, 1, 1])
            columns[0].write(name)
            columns[1].write(str(max_single))
            term_mark = columns[2].number_input(
                f"{code} term",
                min_value=0,
                max_value=max_single,
                value=term_saved,
                step=1,
                key=f"tm_{student['id']}_{term}_{max_single}_{code}",
                label_visibility="collapsed",
            )
            obtained = int(term_mark)
            running_total += obtained
            grade, _css = grade_meta(obtained, max_single)
            columns[3].write(grade)
            entered[code] = {"ut1": 0, "term": obtained}

    percentage = percentage_of(running_total, obt_out_of)
    grade, _css = grade_meta(percentage, 100)
    metric_cols = st.columns(4)
    metric_cols[0].metric("Total", f"{running_total}/{obt_out_of}")
    metric_cols[1].metric("Percentage", f"{percentage:.2f}%")
    metric_cols[2].metric("Grade", grade)
    metric_cols[3].metric("Result", result_label(percentage))

    st.subheader(cfg["grading_title"])
    grade_options = ["", *sorted(GRADE_LETTERS, key=lambda item: [band[1] for band in GRADE_BANDS].index(item))]
    co_values = {}
    co_columns = st.columns(min(4, len(grading_areas)))
    for idx, area in enumerate(grading_areas):
        col = co_columns[idx % len(co_columns)]
        current = show_text(saved_co.get(area))
        options = grade_options if current in grade_options else [current, *grade_options]
        co_values[area] = col.selectbox(
            area,
            options,
            index=options.index(current) if current in options else 0,
            key=f"co_{student['id']}_{term}_{area}",
        )

    remark_default = show_text(record["teacher_remark"]) if record else ""
    remark = st.text_area(
        "Teacher's remark",
        value=remark_default,
        max_chars=REMARK_LIMIT,
        key=f"remark_{student['id']}_{term}",
    )
    saved_date = record["result_date"] if record and record["result_date"] else date.today()
    if isinstance(saved_date, datetime):
        saved_date = saved_date.date()
    result_date = st.date_input("Result date", value=saved_date, key=f"date_{student['id']}_{term}")
    if st.button("Save marks", type="primary"):
        try:
            save_term_record(
                student["id"],
                term,
                entered,
                co_values,
                remark,
                result_date,
                subjects=class_subjects,
                grading_areas=grading_areas,
                has_ut=has_ut,
                max_single=max_single,
            )
        except Exception as exc:
            st.error(f"Could not save marks. {public_db_error(exc)}")
            return
        st.success(f"Saved {term} marks for {student['full_name']}.")


def offer_pdf(token: str, filename: str, pdf: bytes) -> None:
    st.session_state["pdf_token"] = token
    st.session_state["pdf_filename"] = filename
    st.session_state["pdf_bytes"] = pdf


def render_pdf_download(token: str) -> None:
    if st.session_state.get("pdf_token") != token:
        return
    st.download_button(
        "Download PDF",
        data=st.session_state["pdf_bytes"],
        file_name=st.session_state["pdf_filename"],
        mime="application/pdf",
        type="primary",
    )


def render_pdfs(user: dict) -> None:
    st.caption(
        "Class rank is calculated for every student in the class, including students "
        "with no saved marks (they count as 0). Select 1st Term, 2nd Term, or Term 3 for individual "
        "term cards, or choose Final Term for the consolidated 3-term average report card."
    )
    term = st.radio("Report term", PRINT_TERMS, horizontal=True, key="pdf_term")
    classes = class_names_for(None, user)
    if not classes:
        st.error("No class is assigned to this account.")
        return

    st.subheader("1. Single student")
    single_class = classes[0] if len(classes) == 1 else st.selectbox("Class", classes, key="pdf_single_class")
    single_students = _cached_students_query(single_class, None, False)
    if not single_students:
        st.info("This class has no students.")
    else:
        choices = student_choices(single_students)
        labels = [label for label, _student in choices]
        selected_label = st.selectbox("Student", labels, key="pdf_single_student")
        student = choices[labels.index(selected_label)][1]
        token = f"single:{single_class}:{student['id']}:{term}"
        if st.button("Build single-student PDF", type="primary"):
            if not can_access_class(user, student["class_name"]):
                st.error("You can only download report cards for your assigned class.")
            else:
                progress = st.progress(0.0, text="Preparing the report card")
                try:
                    pdf = build_pdf(
                        [student],
                        term,
                        on_progress=lambda done, total: progress.progress(done / total),
                    )
                except Exception as exc:
                    progress.empty()
                    st.error(f"Could not build the PDF. {public_db_error(exc)}")
                else:
                    progress.empty()
                    filename = f"Report_{safe_filename(student['full_name'])}_{safe_filename(term)}.pdf"
                    offer_pdf(token, filename, pdf)
                    st.success("Report card ready.")
        render_pdf_download(token)

    st.divider()
    st.subheader("2. Particular whole class")
    class_for_pdf = classes[0] if len(classes) == 1 else st.selectbox("Class", classes, key="pdf_class_name")
    class_students = _cached_students_query(class_for_pdf, None, False)
    st.caption(f"{len(class_students)} student(s), alphabetical by full name, one page each.")
    token = f"class:{class_for_pdf}:{term}"
    if class_students and st.button("Build whole-class PDF", type="primary"):
        if not can_access_class(user, class_for_pdf):
            st.error("You can only download report cards for your assigned class.")
        else:
            progress = st.progress(0.0, text="Preparing class report cards")
            try:
                pdf = build_pdf(
                    class_students,
                    term,
                    on_progress=lambda done, total: progress.progress(
                        done / total,
                        text=f"Preparing class report cards ({done}/{total})",
                    ),
                )
            except Exception as exc:
                progress.empty()
                st.error(f"Could not build the PDF. {public_db_error(exc)}")
            else:
                progress.empty()
                offer_pdf(token, f"Report_{safe_filename(class_for_pdf)}_{safe_filename(term)}.pdf", pdf)
                st.success("Class PDF ready.")
    render_pdf_download(token)

    st.divider()
    st.subheader("3. Whole school (all classes)")
    if user["role"] != "admin":
        st.info("Whole-school PDFs are available to administrators only.")
        return
    school_students = _cached_students_query(None, None, True)
    st.caption(
        f"{len(school_students)} student(s), ordered by class rank and then by full name, one page each."
    )
    token = f"school:{term}"
    if school_students and st.button("Build whole-school PDF", type="primary"):
        progress = st.progress(0.0, text="Preparing school report cards")
        try:
            pdf = build_pdf(
                school_students,
                term,
                on_progress=lambda done, total: progress.progress(
                    done / total,
                    text=f"Preparing school report cards ({done}/{total})",
                ),
            )
        except Exception as exc:
            progress.empty()
            st.error(f"Could not build the PDF. {public_db_error(exc)}")
        else:
            progress.empty()
            offer_pdf(token, f"Report_All_Classes_{safe_filename(term)}.pdf", pdf)
            st.success("Whole-school PDF ready.")
    render_pdf_download(token)


def _plot_class_strength_chart(class_df: pd.DataFrame):
    fig, ax = plt.subplots(figsize=(9.5, 3.8), dpi=140)
    labels = class_df["Class"].tolist()
    boys = class_df["Boys"].tolist()
    girls = class_df["Girls"].tolist()
    unspecified = class_df["Unspecified"].tolist()
    x = list(range(len(labels)))
    has_unspec = any(v > 0 for v in unspecified)

    if has_unspec:
        w = 0.26
        b1 = ax.bar([i - w for i in x], boys, width=w, color="#0b3a66", label="Boys")
        b2 = ax.bar(x, girls, width=w, color="#d0892b", label="Girls")
        b3 = ax.bar([i + w for i in x], unspecified, width=w, color="#8a99a8", label="Unspecified")
        bar_groups = [b1, b2, b3]
    else:
        w = 0.35
        b1 = ax.bar([i - w / 2 for i in x], boys, width=w, color="#0b3a66", label="Boys")
        b2 = ax.bar([i + w / 2 for i in x], girls, width=w, color="#d0892b", label="Girls")
        bar_groups = [b1, b2]

    max_val = max([1, *boys, *girls, *unspecified])
    ax.set_ylim(0, max_val * 1.22)
    ax.set_xticks(x)
    ax.set_xticklabels(
        labels,
        rotation=25 if len(labels) > 6 else 0,
        ha="right" if len(labels) > 6 else "center",
        fontsize=9,
    )
    ax.set_ylabel("Number of Students", fontsize=9)
    ax.set_title("Class-Wise Boys & Girls Strength", fontsize=11, fontweight="bold", pad=10)
    ax.yaxis.grid(True, linestyle="--", linewidth=0.5, color="#d0d7de")
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(frameon=False, fontsize=9)

    for group in bar_groups:
        for bar in group:
            h = int(bar.get_height())
            if h > 0:
                ax.text(
                    bar.get_x() + bar.get_width() / 2,
                    h + max_val * 0.025,
                    str(h),
                    ha="center",
                    va="bottom",
                    fontsize=8,
                    fontweight="bold",
                    color="#1c2b3a",
                )
    fig.tight_layout()
    return fig


def _plot_marks_range_chart(range_df: pd.DataFrame, scope_label: str, term: str):
    fig, ax = plt.subplots(figsize=(9.5, 3.8), dpi=140)
    brackets = range_df["Marks Range (%)"].tolist()
    counts = range_df["Students"].tolist()
    colors = ["#1b7a43", "#2b9348", "#0b3a66", "#2563eb", "#d0892b", "#e09f3e", "#d97706", "#c1121f"]
    x = list(range(len(brackets)))
    bars = ax.bar(x, counts, width=0.58, color=colors[: len(brackets)])

    max_val = max([1, *counts])
    ax.set_ylim(0, max_val * 1.22)
    ax.set_xticks(x)
    ax.set_xticklabels(brackets, fontsize=8.5)
    ax.set_ylabel("Number of Students", fontsize=9)
    ax.set_title(f"Percentage Range Distribution — {scope_label} ({term})", fontsize=11, fontweight="bold", pad=10)
    ax.yaxis.grid(True, linestyle="--", linewidth=0.5, color="#d0d7de")
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    total_evaluated = sum(counts)
    for bar in bars:
        h = int(bar.get_height())
        pct = (h * 100 / total_evaluated) if total_evaluated > 0 else 0.0
        label = f"{h} ({pct:.0f}%)" if h > 0 else "0"
        ax.text(
            bar.get_x() + bar.get_width() / 2,
            h + max_val * 0.025,
            label,
            ha="center",
            va="bottom",
            fontsize=8,
            fontweight="bold",
            color="#1c2b3a",
        )
    fig.tight_layout()
    return fig


def _plot_class_avg_chart(perf_df: pd.DataFrame, term: str):
    fig, ax = plt.subplots(figsize=(9.5, 3.6), dpi=140)
    labels = perf_df["Class"].tolist()
    avgs = perf_df["Avg %"].tolist()
    x = list(range(len(labels)))
    bars = ax.bar(x, avgs, width=0.52, color="#0b3a66")

    ax.set_ylim(0, 112)
    ax.set_yticks([0, 20, 40, 60, 80, 100])
    ax.set_xticks(x)
    ax.set_xticklabels(
        labels,
        rotation=25 if len(labels) > 6 else 0,
        ha="right" if len(labels) > 6 else "center",
        fontsize=9,
    )
    ax.set_ylabel("Average Percentage (%)", fontsize=9)
    ax.set_title(f"Class-Wise Average Percentage ({term})", fontsize=11, fontweight="bold", pad=10)
    ax.yaxis.grid(True, linestyle="--", linewidth=0.5, color="#d0d7de")
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    for bar in bars:
        h = bar.get_height()
        ax.text(
            bar.get_x() + bar.get_width() / 2,
            h + 2.2,
            f"{h:.1f}%",
            ha="center",
            va="bottom",
            fontsize=8,
            fontweight="bold",
            color="#1c2b3a",
        )
    fig.tight_layout()
    return fig


def render_statistics(user: dict) -> None:
    classes = class_names_for(None, user)
    if not classes:
        st.error("No class is assigned to this account.")
        return
    if user["role"] == "admin":
        all_students = _cached_students_query(None, None, True)
    else:
        all_students = _cached_students_query(classes[0], None, False)

    if not all_students:
        st.info("Add students first to view school and class statistics.")
        return

    st.subheader("1. School & Class Strength Overview")
    total_students = len(all_students)
    total_boys = sum(1 for s in all_students if normalize_gender(s.get("gender")) == "Boy")
    total_girls = sum(1 for s in all_students if normalize_gender(s.get("gender")) == "Girl")
    total_unspec = total_students - total_boys - total_girls

    k1, k2, k3, k4 = st.columns(4)
    k1.metric("Total Strength", total_students)
    k2.metric("Total Boys", total_boys, f"{(total_boys * 100 / total_students):.1f}%")
    k3.metric("Total Girls", total_girls, f"{(total_girls * 100 / total_students):.1f}%")
    if total_unspec > 0:
        k4.metric("Gender Not Set", total_unspec, "Update in Manage Students")
    else:
        ratio_text = f"{total_boys}:{total_girls}" if total_girls else f"{total_boys}:0"
        k4.metric("Boys : Girls", ratio_text)

    class_rows = []
    for cls in classes:
        cls_students = [s for s in all_students if s["class_name"] == cls]
        b_cnt = sum(1 for s in cls_students if normalize_gender(s.get("gender")) == "Boy")
        g_cnt = sum(1 for s in cls_students if normalize_gender(s.get("gender")) == "Girl")
        u_cnt = len(cls_students) - b_cnt - g_cnt
        class_rows.append(
            {
                "Class": cls,
                "Total Students": len(cls_students),
                "Boys": b_cnt,
                "Girls": g_cnt,
                "Unspecified": u_cnt,
            }
        )
    class_df = pd.DataFrame(class_rows)

    fig_strength = _plot_class_strength_chart(class_df)
    try:
        st.pyplot(fig_strength, use_container_width=True)
    finally:
        plt.close(fig_strength)

    display_cols = ["Class", "Total Students", "Boys", "Girls"]
    if total_unspec > 0:
        display_cols.append("Unspecified")
    st.dataframe(class_df[display_cols], hide_index=True, use_container_width=True)

    st.divider()

    st.subheader("2. Academic Performance, Position Holders & Marks Range")
    filter_left, filter_right = st.columns([1, 1])
    with filter_left:
        selected_term = st.radio("Select Term", TERMS, horizontal=True, key="stats_term")
    with filter_right:
        if user["role"] == "admin":
            scope_options = ["All classes", *classes]
            selected_scope = st.selectbox("Filter by Class", scope_options, key="stats_scope")
        else:
            selected_scope = classes[0]
            st.caption(f"Showing class: **{selected_scope}**")

    target_classes = classes if selected_scope == "All classes" else [selected_scope]
    scoped_students = [s for s in all_students if s["class_name"] in target_classes]
    student_lookup = {s["id"]: s for s in scoped_students}

    raw_classmates = _cached_classmates_query(tuple(target_classes), selected_term)

    by_student: dict[int, dict] = {}
    for row in raw_classmates:
        sid = row["id"]
        if sid not in by_student or row["marks_json"] is not None:
            by_student[sid] = row

    evaluated_by_class: dict[str, list[dict]] = defaultdict(list)
    all_evaluated: list[dict] = []

    for sid, row in by_student.items():
        if row["marks_json"] is None:
            continue
        cls = row["class_name"]
        cfg = class_config(cls)
        max_single = term_max_marks(cls, selected_term)
        out_of = max_single * len(cfg["subjects"])
        total = total_obtained(
            row["marks_json"],
            cfg["subjects"],
            has_ut=cfg["has_ut"],
            max_single=max_single,
        )
        pct = percentage_of(total, out_of)
        grade, _css = grade_meta(pct, 100)
        stu_meta = student_lookup.get(sid, {})
        entry = {
            "id": sid,
            "full_name": row["full_name"],
            "roll_no": show_text(stu_meta.get("roll_no")) or "—",
            "gender": normalize_gender(stu_meta.get("gender")) or "—",
            "class_name": cls,
            "total": total,
            "out_of": out_of,
            "percentage": pct,
            "grade": grade,
            "passed": pct >= PASS_PERCENT,
        }
        evaluated_by_class[cls].append(entry)
        all_evaluated.append(entry)

    if not all_evaluated:
        st.info(f"No marks have been saved yet for **{selected_scope}** in **{selected_term}**.")
        return

    avg_pct = sum(float(e["percentage"]) for e in all_evaluated) / len(all_evaluated)
    passed_count = sum(1 for e in all_evaluated if e["passed"])
    pass_rate = (passed_count * 100) / len(all_evaluated)

    m1, m2, m3, m4 = st.columns(4)
    m1.metric("Students Evaluated", f"{len(all_evaluated)} / {len(scoped_students)}")
    m2.metric("Average Percentage", f"{avg_pct:.2f}%")
    m3.metric("Passed Students", f"{passed_count} / {len(all_evaluated)}")
    m4.metric("Pass Percentage", f"{pass_rate:.1f}%")

    st.markdown(f"#### Position Holders — 1st, 2nd & 3rd ({selected_term})")
    rank_medals = {1: "1st", 2: "2nd", 3: "3rd"}
    top_rows = []
    for cls in target_classes:
        cls_entries = evaluated_by_class.get(cls, [])
        if not cls_entries:
            continue
        ranks = assign_ranks(cls_entries)
        ranked_entries = sorted(
            cls_entries,
            key=lambda e: (ranks[e["id"]], -e["total"], e["full_name"].lower()),
        )
        for entry in ranked_entries:
            r = ranks[entry["id"]]
            if r in (1, 2, 3):
                top_rows.append(
                    {
                        "Class": cls,
                        "Position": rank_medals[r],
                        "Roll No.": entry["roll_no"],
                        "Student Name": entry["full_name"],
                        "Gender": entry["gender"],
                        "Marks": f"{entry['total']}/{entry['out_of']}",
                        "Percentage": f"{entry['percentage']:.2f}%",
                        "Grade": entry["grade"],
                    }
                )

    if top_rows:
        st.dataframe(pd.DataFrame(top_rows), hide_index=True, use_container_width=True)
    else:
        st.info("No position holders available yet.")

    st.markdown(f"#### Marks Range Distribution ({selected_term})")
    bracket_rows = []
    for minimum, grade_label, band_range, _css in GRADE_BANDS:
        upper = (
            Decimal("100")
            if minimum == Decimal("91")
            else Decimal("90.99")
            if minimum == Decimal("81")
            else Decimal("80.99")
            if minimum == Decimal("71")
            else Decimal("70.99")
            if minimum == Decimal("61")
            else Decimal("60.99")
            if minimum == Decimal("51")
            else Decimal("50.99")
            if minimum == Decimal("41")
            else Decimal("40.99")
            if minimum == Decimal("33")
            else Decimal("32.99")
        )
        matched = [e for e in all_evaluated if minimum <= e["percentage"] <= upper]
        boys_in_band = sum(1 for e in matched if e["gender"] == "Boy")
        girls_in_band = sum(1 for e in matched if e["gender"] == "Girl")
        share = (len(matched) * 100 / len(all_evaluated)) if all_evaluated else 0.0
        bracket_rows.append(
            {
                "Marks Range (%)": f"{band_range}% ({grade_label})",
                "Grade": grade_label,
                "Students": len(matched),
                "Boys": boys_in_band,
                "Girls": girls_in_band,
                "Share (%)": f"{share:.1f}%",
            }
        )
    range_df = pd.DataFrame(bracket_rows)

    fig_ranges = _plot_marks_range_chart(range_df, selected_scope, selected_term)
    try:
        st.pyplot(fig_ranges, use_container_width=True)
    finally:
        plt.close(fig_ranges)

    st.dataframe(range_df, hide_index=True, use_container_width=True)

    if selected_scope == "All classes" and len(evaluated_by_class) > 1:
        st.markdown(f"#### Class-Wise Academic Summary ({selected_term})")
        perf_rows = []
        for cls in target_classes:
            cls_entries = evaluated_by_class.get(cls, [])
            if not cls_entries:
                continue
            cls_avg = sum(float(e["percentage"]) for e in cls_entries) / len(cls_entries)
            cls_pass = sum(1 for e in cls_entries if e["passed"])
            perf_rows.append(
                {
                    "Class": cls,
                    "Evaluated": len(cls_entries),
                    "Avg %": round(cls_avg, 2),
                    "Highest %": f"{max(e['percentage'] for e in cls_entries):.2f}%",
                    "Pass Rate": f"{(cls_pass * 100 / len(cls_entries)):.1f}%",
                }
            )
        perf_df = pd.DataFrame(perf_rows)
        fig_avg = _plot_class_avg_chart(perf_df, selected_term)
        try:
            st.pyplot(fig_avg, use_container_width=True)
        finally:
            plt.close(fig_avg)
        st.dataframe(perf_df, hide_index=True, use_container_width=True)


def render_app(user: dict) -> None:
    st.title("MODEL PUBLIC SCHOOL")
    st.caption("Enter marks, compute results and class ranks, and print A4 report cards.")
    render_sidebar(user)
    students_tab, marks_tab, pdf_tab, stats_tab = st.tabs(
        [
            "Manage Students",
            "Enter Marks & Remarks",
            "Generate & Download PDFs",
            "School Statistics",
        ]
    )
    with students_tab:
        render_students(user)
    with marks_tab:
        render_marks(user)
    with pdf_tab:
        render_pdfs(user)
    with stats_tab:
        render_statistics(user)


def main() -> None:
    st.set_page_config(
        page_title="MODEL PUBLIC SCHOOL — Report Cards",
        page_icon=":school:",
        layout="wide",
    )
    url = database_url()
    if not database_url_ready(url):
        render_setup_help()
        return
    if not st.session_state.get("db_ready"):
        try:
            with db() as conn:
                ready = tables_ready(conn)
        except Exception as exc:
            st.title("MODEL PUBLIC SCHOOL")
            st.error("Could not connect to the database.")
            st.caption(public_db_error(exc))
            return
        if not ready:
            st.title("MODEL PUBLIC SCHOOL")
            st.error("The database is connected, but the report-card tables are missing.")
            st.markdown("Run `schema.sql` in the Supabase SQL editor, then reload this page.")
            return
        st.session_state["db_ready"] = True
    user = st.session_state.get("user")
    if not user:
        render_login()
        return
    render_app(user)


if __name__ == "__main__":
    main()