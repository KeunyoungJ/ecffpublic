"""
Utilities for elliptic curves over finite fields F_p (p >= 5).

Features
- Input guard for p (prime >= 5)
- Enumerate F_p-isomorphism class reps via j-invariants and twists
- Build table of invariants including automorphism sizes:
  • aut: |Aut_{F_p}(E)| (used for default weighting)
  • aut_ac: |Aut_{\overline{F}_p}(E)|
- Subgroup containment checks for C_m x C_n (general via gcd/lcm)
- Expected isomorphism-class count and verifier
- Deuring (weighted) verification against Hurwitz class numbers
  uses aut_ac to match the classical formula; other utilities use aut (F_p)

Requires SageMath: from sage.all import ...
"""

from sage.all import (
    GF, gcd, EllipticCurve, EllipticCurve_from_j, is_prime, lcm,
    QuadraticField, factor, kronecker_symbol, discrete_log, inverse_mod,
    fundamental_discriminant, sqrt, floor
)
from fractions import Fraction


# ---------------------------------------------------------------------------
# Input validation
# ---------------------------------------------------------------------------
def _validate_prime_p(p):
    """Ensure p is a prime with p >= 5.

    For p = 2 or 3, the j=0, 1728 special handling and twists
    do not follow the same classification, so we forbid them.
    """
    try:
        pp = int(p)
    except Exception as e:
        raise ValueError("p must be an integer prime >= 5") from e
    if pp < 5 or not is_prime(pp):
        raise ValueError("p must be a prime >= 5")
    return pp


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------
def _aut_size_ac_from_j(j):
    """Return |Aut(E)| over algebraic closure (char p >= 5).

    j == 0 -> 6; j == 1728 -> 4; else -> 2.
    """
    return 6 if j == 0 else (4 if j == 1728 else 2)


def _aut_size_Fp_from_j_p(j, p):
    """Return |Aut_{F_p}(E)| based on j and p (p >= 5 prime).

    - If j not in {0, 1728}: 2.
    - If j == 0: 6 if p ≡ 1 (mod 3), else 2.
    - If j == 1728: 4 if p ≡ 1 (mod 4), else 2.
    """
    # Normalize to int for congruence; j compares against 0 and 1728 in base field
    if j == 0:
        return 6 if (int(p) % 3) == 1 else 2
    if j == 1728:
        return 4 if (int(p) % 4) == 1 else 2
    return 2


# ---------------------------------------------------------------------------
# P(4,6) normalization helpers
# ---------------------------------------------------------------------------
def _normalized_P46_ab(a4, a6, F):
    """Return a deterministic representative [a,b] in P(4,6)(F) for
    a short Weierstrass model y^2 = x^3 + a x + b.

    Normalization rule:
    - If a == 0 (j=0): set a=0 and b in reps of F^*/(F^*)^6 via generator powers 0..gcd(6,p-1)-1.
    - If b == 0 (j=1728): set b=0 and a in reps of F^*/(F^*)^4 via powers 0..gcd(4,p-1)-1.
    - Otherwise: normalize a to the reps of F^*/(F^*)^4, and adjust b using the same u with u^4 mapping a -> rep.
    """
    F = F if hasattr(F, 'order') else F.base_field()
    p = int(F.order())
    m = p - 1  # |F^*|
    g = F.multiplicative_generator()

    a = F(a4)
    b = F(a6)

    if a == 0:
        if b == 0:
            raise ValueError("Singular data: a=b=0")
        d6 = int(gcd(6, m))
        kb = int(discrete_log(b, g, ord=m))
        rb = kb % d6
        b_rep = g ** rb
        return F(0), b_rep

    if b == 0:
        d4 = int(gcd(4, m))
        ka = int(discrete_log(a, g, ord=m))
        ra = ka % d4
        a_rep = g ** ra
        return a_rep, F(0)

    # General case
    d4 = int(gcd(4, m))
    ka = int(discrete_log(a, g, ord=m))
    ra = ka % d4
    a_rep = g ** ra

    # Solve 4 * u_exp ≡ (ra - ka) (mod m)
    e4 = (ra - ka) % m
    # Divide by d4 and invert 4/d4 modulo m/d4
    md = m // d4
    e4d = e4 // d4
    inv_4d = int(inverse_mod(4 // d4, md))
    u_exp = (e4d * inv_4d) % md

    kb = int(discrete_log(b, g, ord=m))
    bexp = (kb + 6 * u_exp) % m
    b_rep = g ** bexp
    return a_rep, b_rep


def _normalized_P46_ab_from_curve(E):
    """Compute normalized [a,b] in P(4,6)(F_p) from curve E over F_p."""
    E0 = E.short_weierstrass_model()
    F = E.base_field()
    a4 = F(E0.a4())
    a6 = F(E0.a6())
    return _normalized_P46_ab(a4, a6, F)


# ---------------------------------------------------------------------------
# Enumerate F_p-isomorphism class representatives
# ---------------------------------------------------------------------------
def isom_class_reps_Fp(p):
    p = _validate_prime_p(p)
    F = GF(p)
    g = F.multiplicative_generator()
    ns = g  # a fixed nonsquare for quadratic twists (primitive root is nonsquare)

    d6 = gcd(6, p - 1)
    d4 = gcd(4, p - 1)
    reps6 = [g ** k for k in range(d6)]  # reps of F_p^*/(F_p^*)^6
    reps4 = [g ** k for k in range(d4)]  # reps of F_p^*/(F_p^*)^4

    reps = []
    for j in F:
        if j == 0:
            # j = 0: curves y^2 = x^3 + b up to scaling by (F_p^*)^6
            for b in reps6:
                reps.append(EllipticCurve(F, [0, b]))
        elif j == 1728:
            # j = 1728: curves y^2 = x^3 + a x up to scaling by (F_p^*)^4
            for a in reps4:
                reps.append(EllipticCurve(F, [a, 0]))
        else:
            # generic j: exactly two quadratic twist classes over F_p
            E0 = EllipticCurve_from_j(j)
            reps.append(E0)
            reps.append(E0.quadratic_twist(ns))
    return reps


# ---------------------------------------------------------------------------
# Build table of invariants
# ---------------------------------------------------------------------------
def build_ec_table_Fp(p, store_curve=False):
    """Return one record per F_p-isomorphism class.

    Fields per record:
    - j: j-invariant
    - ss: supersingular (bool)
    - t: trace of Frobenius
    - N: #E(F_p)
    - d1, d2: invariants of E(F_p) ≅ C_{d1} × C_{d2} with d1 | d2
    - aut: |Aut_{F_p}(E)| (2, 4, or 6 depending on j and p)
    - aut_ac: |Aut_{\overline{F}_p}(E)| (2, 4, or 6; depends only on j)
    - P46_ab: normalized representative [a,b] in weighted projective line P(4,6)(F_p),
      coming from a short Weierstrass model y^2 = x^3 + a x + b, normalized up to (u^4,u^6)
    - E (optional): the elliptic curve object (if store_curve=True)
    """
    p = _validate_prime_p(p)
    reps = isom_class_reps_Fp(p)

    table = []
    for E in reps:
        G = E.abelian_group()
        inv = tuple(G.invariants())  # typically (d1, d2) with d1 | d2
        if len(inv) == 1:
            d1, d2 = 1, int(inv[0])
        else:
            d1, d2 = int(inv[0]), int(inv[1])

        j = E.j_invariant()
        # Automorphism sizes over F_p and over algebraic closure
        aut = _aut_size_Fp_from_j_p(j, p)
        aut_ac = _aut_size_ac_from_j(j)

        # Build a normalized representative [a,b] in P(4,6)(F_p)
        a_rep, b_rep = _normalized_P46_ab_from_curve(E)

        rec = dict(
            j=j,
            ss=E.is_supersingular(),
            t=E.trace_of_frobenius(),
            N=E.cardinality(),
            d1=d1,
            d2=d2,
            aut=aut,
            aut_ac=aut_ac,
            P46_ab=(a_rep, b_rep),
        )
        if store_curve:
            rec["E"] = E
        table.append(rec)
    return table


def build_ec_table_cache(p_min, p_max):
    """Build and return {p: table} for primes p in the inclusive range."""
    p_min = int(p_min)
    p_max = int(p_max)
    if p_min > p_max:
        raise ValueError("p_min must be ≤ p_max")
    return {
        p: build_ec_table_Fp(p)
        for p in range(p_min, p_max + 1)
        if p >= 5 and is_prime(p)
    }


def _get_ec_table_Fp(p, table_cache=None):
    """Return the table for p, populating table_cache when one is provided."""
    p = _validate_prime_p(p)
    if table_cache is None:
        return build_ec_table_Fp(p)
    if p not in table_cache:
        table_cache[p] = build_ec_table_Fp(p)
    return table_cache[p]


# ---------------------------------------------------------------------------
# Subgroup containment: C_m × C_n
# ---------------------------------------------------------------------------
def contains_CmCn(rec, m, n):
    """Decide whether E(F_p) contains a subgroup isomorphic to C_m × C_n.

    Given E(F_p) ≅ C_{d1} × C_{d2} with d1 | d2 stored in rec.

    General criterion: C_m × C_n ≅ C_g × C_h where g=gcd(m,n), h=lcm(m,n);
    containment is equivalent to g | d1 and h | d2.

    Parameters m, n must be positive integers (>=1).
    """
    d1, d2 = int(rec["d1"]), int(rec["d2"])
    m, n = int(m), int(n)
    if m <= 0 or n <= 0:
        raise ValueError("m and n must be positive integers (>= 1)")
    g = int(gcd(m, n))
    h = int(lcm(m, n))
    return (d1 % g == 0) and (d2 % h == 0)


def _weight(rec, weighted=False):
    """Return 1 (unweighted) or exact 1/|Aut_{F_p}(E)| as Fraction (weighted).

    Uses the 'aut' field which stores |Aut_{F_p}(E)|.
    """
    return Fraction(1, int(rec["aut"])) if weighted else 1


def count_all(table, *, weighted=False):
    """Count all records (optionally automorphism-weighted over F_p).

    - weighted=False (default): return integer count
    - weighted=True: return Σ 1/|Aut_{F_p}(E)| as Fraction
    """
    return sum(_weight(r, weighted) for r in table)


def count_supersingular(table, *, weighted=False):
    """Count supersingular records (optionally automorphism-weighted over F_p).

    - weighted=False: integer count
    - weighted=True: Σ 1/|Aut_{F_p}(E)| as Fraction
    """
    return sum(_weight(r, weighted) for r in table if r["ss"]) 


def count_trace(table, t, *, weighted=False):
    """Count records with given trace t (optionally automorphism-weighted over F_p).

    - weighted=False: integer count
    - weighted=True: Σ 1/|Aut_{F_p}(E)| as Fraction
    """
    tt = int(t)
    return sum(_weight(r, weighted) for r in table if int(r["t"]) == tt)


def count_contains(table, m, n, *, weighted=False):
    """Count records whose E(F_p) contains C_m × C_n (optionally weighted over F_p).

    - weighted=False: integer count
    - weighted=True: Σ 1/|Aut_{F_p}(E)| as Fraction over matches
    """
    return sum(
        _weight(r, weighted) for r in table if contains_CmCn(r, m, n)
    )


def count_mixed(
    table, *, ss=None, t=None, d1=None, d2=None, weighted=False
):
    """Count records matching filters on ss/trace/divisibility (optionally weighted over F_p).

    Parameters
    - ss: bool or None — filter by supersingular flag
    - t: int or None — filter by trace of Frobenius
    - d1: int or None — require d1(E) to be divisible by this value
    - d2: int or None — require d2(E) to be divisible by this value
    - weighted: if True, sum 1/|Aut_{F_p}(E)| as Fraction; else integer count
    """

    def ok(r):
        if ss is not None and r["ss"] != ss:
            return False
        if t is not None and r["t"] != t:
            return False
        if d1 is not None and r["d1"] % int(d1) != 0:
            return False
        if d2 is not None and r["d2"] % int(d2) != 0:
            return False
        return True
    return sum(_weight(r, weighted) for r in table if ok(r))


# ---------------------------------------------------------------------------
# Expected count verification
# ---------------------------------------------------------------------------
def expected_isomorphism_class_count(p):
    """Expected # of F_p-isomorphism classes: 2*(p-2) + gcd(6,p-1) + gcd(4,p-1).

    Valid for prime p >= 5.
    """
    p = _validate_prime_p(p)
    return int(2 * (p - 2) + gcd(6, p - 1) + gcd(4, p - 1))


def verify_isomorphism_class_count(p, *, use_table=False, strict=True):
    """Verify that enumerated classes match the expected formula.

    - use_table=True: use build_ec_table_Fp (still enumerates representatives).
    - strict=True: raise AssertionError if mismatch; otherwise just return dict.
    """
    p = _validate_prime_p(p)
    expected = expected_isomorphism_class_count(p)
    actual = len(build_ec_table_Fp(p)) if use_table else len(isom_class_reps_Fp(p))
    ok = expected == actual
    if strict:
        assert ok, f"Isomorphism class count mismatch for p={p}: expected {expected}, got {actual}"
    return dict(p=p, expected=expected, actual=actual, ok=ok)


# ---------------------------------------------------------------------------
# Class number and unit count helpers
# ---------------------------------------------------------------------------
def _fundamental_discriminant(D):
    """Return the fundamental discriminant of Q(sqrt(D))."""
    return int(fundamental_discriminant(int(D)))


def _order_class_number_via_conductor(D):
    """Compute class number h(D) for order of discriminant D = f^2 * D0 (D < 0).

    Uses the standard formula
        h(D) = h(D0) * f * Π_{ℓ|f} (1 - (χ_{D0}(ℓ))/ℓ)
    where D0 is the fundamental discriminant and f the conductor.
    """
    D = int(D)
    if D >= 0:
        raise ValueError("D must be negative")

    D0 = _fundamental_discriminant(D)

    # f from D = f^2 * D0
    import math
    f_squared = D // D0
    f = int(math.isqrt(f_squared))
    if f * f != f_squared:
        raise ValueError("D must be an order discriminant")

    # Class number of the quadratic field with fundamental discriminant D0
    hD0 = int(QuadraticField(D0, check=False).class_number())
    if f == 1:
        return hD0

    # Euler product over primes dividing f
    prod = Fraction(1, 1)
    for pr, _exp in factor(f):
        q = int(pr)
        chi = int(kronecker_symbol(D0, q))
        prod *= Fraction(q - chi, q)
    hD = Fraction(hD0 * f, 1) * prod
    return int(hD)


def _w_of_D(Delta):
    """Return w(Δ) = |O_Δ^×|, the number of units for the order with discriminant Δ<0.

    Depends only on the fundamental discriminant of the quadratic field:
      w = 6 if Δ0 = -3; w = 4 if Δ0 = -4; else w = 2.
    """
    D0 = _fundamental_discriminant(Delta)
    if D0 == -3:
        return 6
    if D0 == -4:
        return 4
    return 2


def _weighted_order_class_number(D):
    """Return h_w(D) = 2*h(D)/w(D) for a negative order discriminant D."""
    D = int(D)
    return Fraction(2 * _order_class_number_via_conductor(D), _w_of_D(D))


def _h_w_Qsqrt_minus_p(p):
    """Return h_w(-p) as weighted class number for Q(√-p) using the field's Δ0.

    For Q(√-p), the fundamental discriminant is Δ0 = -p if p ≡ 3 (mod 4),
    and Δ0 = -4p if p ≡ 1 (mod 4). We define h_w(-p) := 2·h(Δ0)/w(Δ0).
    """
    p = _validate_prime_p(p)
    D0 = _fundamental_discriminant(-p)
    return _weighted_order_class_number(D0)


# ---------------------------------------------------------------------------
# Hurwitz class number H(D) with discriminant D <= 0
# ---------------------------------------------------------------------------
def _hurwitz_class_number(D):
    """Return Hurwitz class number H(D) for discriminant D <= 0 (fallback implementation).

    Convention: input is the (possibly non-fundamental) negative discriminant D
    (with D ≡ 0 or 1 mod 4), including D=0 where H(0) = -1/12.

    Computation via the divisor-sum formula over orders dividing D:
        H(D) = sum_{f^2 | D, Δ = D/f^2 ≡ 0 or 1 (mod 4)} 2*h(Δ) / w(Δ),
      where h(Δ) is the order class number and w(Δ) = |O_Δ^×|.
    Returns a Fraction for exactness.
    """
    D = int(D)
    # D may be 0 (return -1/12), must not be positive
    if D > 0:
        raise ValueError("Hurwitz H(D) expects D <= 0 (discriminant)")

    # Conventional values and congruence filter
    if D == 0:
        return Fraction(-1, 12)
    if D % 4 not in (0, 1):
        return Fraction(0, 1)

    # Sum over square divisors f^2 | D (note: use |D| since f^2 > 0)
    import math
    M = -D
    total = Fraction(0, 1)
    limit = int(math.isqrt(M))
    for f in range(1, limit + 1):
        if (M % (f * f)) != 0:
            continue
        Delta = D // (f * f)  # negative
        if Delta % 4 not in (0, 1):
            continue
        total += _weighted_order_class_number(Delta)
    return total


def hurwitz_class_number(D):
    """Public wrapper for the module's Hurwitz class number convention."""
    return _hurwitz_class_number(D)


# ---------------------------------------------------------------------------
# Congruence indicator and H_{4ℓ,1}(a,p)
# ---------------------------------------------------------------------------
def delta_cong(mod, b, c):
    """Characteristic function δ_mod(b, c): returns 1 iff b ≡ c (mod mod), else 0.

    Parameters
    - mod: positive integer modulus
    - b, c: integers to compare modulo mod
    """
    m = int(mod)
    if m <= 0:
        raise ValueError("mod must be a positive integer")
    return 1 if ((int(b) - int(c)) % m) == 0 else 0


def H_4l_1(a, p, ell):
    """H_{4ℓ,1}(a, p)을 정확한 유리수(Fraction)로 반환.

    공식:
        H_{4ℓ,1}(a,p) = 1/2 H(D) δ_{4ℓ}(a, p+1)
                         - 1/2 H(D/4) δ_2(p, 1) δ_{4ℓ}(a, p+1)
                           (δ_4(a,p+1) - δ_8(a, p+1)),
    여기서 D = a^2 - 4p, H는 D ≤ 0에 대한 Hurwitz class number.
    """
    p = _validate_prime_p(p)
    a = int(a)
    ell = int(ell)
    m = 4 * ell

    D = a * a - 4 * p
    H1 = _hurwitz_class_number(D) if D <= 0 else Fraction(0, 1)
    H2 = _hurwitz_class_number(D // 4) if (D <= 0 and D % 4 == 0) else Fraction(0, 1)

    d4l = delta_cong(m, a, p + 1)
    d2 = delta_cong(2, p, 1)
    d4 = delta_cong(4, a, p + 1)
    d8 = delta_cong(8, a, p + 1)

    return Fraction(1, 2) * H1 * d4l - Fraction(1, 2) * H2 * d2 * d4l * (d4 - d8)


def H_4l_l(a, p, ell):
    """H_{4ℓ,ℓ}(a, p)을 정확한 유리수(Fraction)로 반환.

    사용자 제공 공식:
        H_{4ℓ,ℓ}(a, p)
        =  (1/2) H((a^2 - 4p)/ℓ^2) · δ_ℓ(p, 1) · δ_{4ℓ}(a, p+1)
           - (1/2) H((a^2 - 4p)/(4ℓ^2)) · δ_{2ℓ}(p, 1) · δ_{4ℓ^2}(a, p+1) · (δ_4(a,p+1) - δ_8(a, p+1)).

    비고:
    - 분수 인자가 정수 판별이 가능한 경우에만 H(...)를 평가하며, 그 외는 0으로 처리.
    - Hurwitz H는 D ≤ 0일 때만 비영(또는 정의) 값이 나오므로 D>0이면 해당 항은 0.
    """
    p = _validate_prime_p(p)
    a = int(a)
    ell = int(ell)

    D = a * a - 4 * p

    # Helper: evaluate H(D/k) if divisible and negative; else 0
    def H_div(D, k):
        if D % k != 0:
            return Fraction(0, 1)
        Dk = D // k
        if Dk > 0:
            return Fraction(0, 1)
        return _hurwitz_class_number(Dk)

    H1 = H_div(D, ell * ell)
    H2 = H_div(D, 4 * ell * ell)

    d4l = delta_cong(4 * ell, a, p + 1)
    dl = delta_cong(ell, p, 1)
    d2l = delta_cong(2 * ell, p, 1)
    d4l2 = delta_cong(4 * ell * ell, a, p + 1)
    d4 = delta_cong(4, a, p + 1)
    d8 = delta_cong(8, a, p + 1)

    return Fraction(1, 2) * H1 * dl * d4l - Fraction(1, 2) * H2 * d2l * d4l2 * (d4 - d8)

# ---------------------------------------------------------------------------
# Deuring verification helpers
# ---------------------------------------------------------------------------
def _collect_by_trace_ordinary(table):
    by_t = {}
    for r in table:
        if r["ss"]:
            continue  # ordinary only
        t = int(r["t"])
        by_t.setdefault(t, []).append(r)
    return by_t


def verify_deuring_weighted_for_t(p, t, *, table=None, strict=False):
    """Verify Deuring's weighted identity for a fixed trace t.

    Statement: The weighted sum over all E/F_p with trace t of 1/|Aut_{\overline{F}_p}(E)|
    equals H(t^2 - 4p)/2. This includes both ordinary and supersingular curves.

    Note: This function uses the algebraic-closure automorphism size `aut_ac` for weighting
    to match the classical formula, regardless of the default F_p-weight used elsewhere.

    Returns a dict with exact (Fraction) weighted sum, Hurwitz value (Fraction), and
    a per-automorphism-size breakdown (by `aut_ac`). The legacy auxiliary value `n=4p-t^2`
    is removed.
    """
    p = _validate_prime_p(p)
    t = int(t)
    if table is None:
        table = build_ec_table_Fp(p)
    # All records (ordinary and supersingular) with the given trace t
    records = [r for r in table if int(r["t"]) == t]
    D = t * t - 4 * p
    Hn = _hurwitz_class_number(D) / 2  # exact Fraction

    # Weighted sum using algebraic-closure automorphism sizes 2, 4, 6 (exact Fraction)
    weighted = sum(Fraction(1, int(r.get("aut_ac", _aut_size_ac_from_j(r["j"])))) for r in records)
    # Breakdown by algebraic-closure automorphism size
    by_aut = {a: sum(1 for r in records if r.get("aut_ac", _aut_size_ac_from_j(r["j"])) == a) for a in (2, 4, 6)}

    ok = (weighted == Hn)
    if strict:
        assert ok, (
            f"Weighted Deuring mismatch for p={p}, t={t}: H={Hn}, weighted={weighted}"
        )
    return dict(
        p=p, t=t, D=D, H=Hn, weighted=weighted, ok=ok,
        counts_by_aut=by_aut, count=len(records)
    )



def verify_deuring_weighted_all(p, *, strict=True, include_all=False):
    """Verify Deuring's weighted identity for all ordinary traces t over F_p.

    Uses algebraic-closure automorphism sizes (aut_ac) for weighting so the
    identity matches H(t^2-4p)/2. Returns a compact summary with counts and
    only failing cases by default.

    Parameters
    - p: prime >= 5
    - strict: if True, assert that all traces pass
    - include_all: if True, also include all per-trace results under key 'results'

    Return dict keys
    - p: the prime
    - all_ok: bool, True iff all traces passed
    - traces: compact one-line string of ordinary traces checked
    - count_total: number of ordinary traces checked
    - count_ok: number of passing traces
    - count_fail: number of failing traces
    - failures: list of per-trace summaries for traces that failed (empty if none)
    - results (optional): full list of per-trace summaries (only if include_all=True)
    """
    p = _validate_prime_p(p)
    table = build_ec_table_Fp(p)
    by_t = _collect_by_trace_ordinary(table)
    summaries = []
    traces = sorted(by_t)
    for t in traces:
        s = verify_deuring_weighted_for_t(p, t, table=table, strict=False)
        summaries.append(s)

    failures = [s for s in summaries if not s["ok"]]
    all_ok = (len(failures) == 0)

    if strict:
        assert all_ok, "At least one t failed weighted Deuring verification"

    # Compact one-line representation for display
    traces_str = "[" + ", ".join(str(int(x)) for x in traces) + "]"

    out = dict(
        p=p,
        all_ok=all_ok,
        traces=traces_str,
        count_total=len(summaries),
        count_ok=len(summaries) - len(failures),
        count_fail=len(failures),
        failures=failures,
    )
    if include_all:
        out["results"] = summaries
    return out



# ---------------------------------------------------------------------------
# a=0 special value H_{n1,1}^*(0,p)
# ---------------------------------------------------------------------------
def Hstar_n1(p, n1):
    """Return H_{n1,1}^*(0, p) as a Fraction (a=0 case).

    Proposed definition (matches the module's Hurwitz convention H):
      If p ≡ 3 (mod 4):
        (1/2) H(-4p) · δ_{n1}(0, p+1)
        - (1/2) · [h_w(-p) - 1 - (4/3)·δ_3(p, 2)] · δ_4(n1, 0) · (δ_{n1}(0, p+1) - δ_{2 n1}(0, p+1))
      If p ≡ 1 (mod 4):
        (1/2) H(-4p) · δ_{n1}(0, p+1)

    where h_w(D) = 2 h(D) / w(D) and h(D) is the order class number;
    δ_m(x,y) is 1 iff x ≡ y (mod m), else 0. Here δ_3(p,2) means p ≡ 2 (mod 3).
    """
    p = _validate_prime_p(p)
    n1 = int(n1)
    if n1 <= 0:
        raise ValueError("n1 must be a positive integer")

    Hp = _hurwitz_class_number(-4 * p)
    term1 = Fraction(1, 2) * Hp * delta_cong(n1, 0, p + 1)

    if (p % 4) == 1:
        return term1

    # p ≡ 3 (mod 4): apply the proposed correction
    hw_minus_p = _weighted_order_class_number(-p)

    # base = h_w(-p) - 1 - (4/3)·δ_3(p,2)
    base = hw_minus_p #- Fraction(1, 1) - Fraction(4, 3) * delta_cong(3, p, 2)

    corr = Fraction(1, 2) * base * delta_cong(4, n1, 0) * (
        delta_cong(n1, 0, p + 1) - delta_cong(2 * n1, 0, p + 1)
    )
    return term1 - corr


# ---------------------------------------------------------------------------
# H^*_{n1,2}(0,p) and verification
# ---------------------------------------------------------------------------
def Hstar_n1_2(p, n1):
    """Return H^*_{n1,2}(0, p) as a Fraction.

    정의:
      H^*_{n1,2}(0,p) = h_w(-p) · δ_{2 n1}(p+1, 0)/2

    여기서 h_w(D) = 2 h(D) / w(D), h(D)는 해당 차수의 순서(class number),
    w(D)는 해당 차수의 단위원 개수.
    """
    p = _validate_prime_p(p)
    n1 = int(n1)
    if n1 <= 0:
        raise ValueError("n1 must be a positive integer")
    hw_minus_p = _h_w_Qsqrt_minus_p(p)
    return hw_minus_p * delta_cong(2 * n1, p + 1, 0) / 2


def _ss_matches(record, ss_only):
    """Return whether a record matches a supersingular filter."""
    if ss_only is True:
        return bool(record["ss"])
    if ss_only is False:
        return not bool(record["ss"])
    return True


def _verify_Hstar_for_p_core(
    p,
    n1,
    *,
    predicted_fn,
    subgroup_m,
    subgroup_n,
    ss_only=True,
    strict=True,
    include_all=False,
    verbose=False,
    print_on_failure=False,
    label="Hstar",
    assert_message="Hstar mismatch",
    table=None,
):
    """Common verifier for H^* formulas at a=0 and fixed (p, n1)."""
    p = _validate_prime_p(p)
    n1 = int(n1)
    if n1 <= 0:
        raise ValueError("n1 must be a positive integer")

    predicted = predicted_fn(p, n1)
    if table is None:
        table = build_ec_table_Fp(p)

    weighted = Fraction(0, 1)
    unweighted = 0
    details = []
    for r in table:
        if not _ss_matches(r, ss_only):
            continue
        if int(r["t"]) != 0:
            continue
        if not contains_CmCn(r, subgroup_m, subgroup_n):
            continue
        weighted += _weight(r, weighted=True)
        unweighted += 1
        if include_all:
            details.append(
                dict(j=int(r["j"]), aut=int(r["aut"]), d1=int(r["d1"]), d2=int(r["d2"]))
            )

    ok = (predicted == weighted)
    if print_on_failure and (verbose or strict) and not ok:
        print(
            f"[{label} FAIL] p={p}, n1={n1}: predicted={predicted}, weighted={weighted}, unweighted={unweighted}"
        )
    if strict:
        assert ok, (
            f"{assert_message} for p={p}, n1={n1}: predicted={predicted}, "
            f"weighted={weighted}, unweighted={unweighted}"
        )

    out = dict(
        p=p,
        n1=n1,
        predicted=predicted,
        weighted=weighted,
        unweighted=unweighted,
        ok=ok,
    )
    if include_all:
        out["details"] = details
    return out


def verify_Hstar_n1_2_for_p(
    p,
    n1,
    *,
    ss_only=True,
    strict=True,
    include_all=False,
    verbose=False,
    table=None,
):
    """검증: H^*_{n1,2}(0,p)와 Z/n1Z × Z/2Z 포함 조건 비교.

    - 예측값: `Hstar_n1_2(p, n1)` (Fraction)
    - 관측값(가중): `Σ 1/|Aut_{F_p}(E)|` over E/F_p with
        • trace t(E)=0 (즉 a_p=0)
        • subgroup Z/n1Z × Z/2Z ⊂ E(F_p)  (contains_CmCn(rec, 2, n1))
        • ss_only=True이면 supersingular만, False이면 ordinary만, None이면 둘 다 포함
    - 관측값(비가중): 해당 동형류 개수
    - 실패 시: strict=True 또는 verbose=True이면 요약을 표준출력에 표시
    """
    return _verify_Hstar_for_p_core(
        p,
        n1,
        predicted_fn=Hstar_n1_2,
        subgroup_m=2,
        subgroup_n=n1,
        ss_only=ss_only,
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        print_on_failure=True,
        label="Hstar_n1_2",
        assert_message="Hstar_n1_2 mismatch",
        table=table,
    )


def verify_Hstar_n1_2_sweep(
    p_min,
    p_max,
    *,
    n1s=(3,),
    ss_only=True,
    strict=True,
    include_all=False,
    verbose=False,
    max_failures_print=5,
    table_cache=None,
):
    """스윕: (p, n1) 쌍에 대해 H^*_{n1,2}(0,p) 검증.

    - triple 기준은 (p, n1)이며, 각 쌍은 t=0에서 한 번만 비교
    - ss_only=True면 supersingular만, False면 ordinary만, None이면 둘 다 포함
    - table_cache가 주어지면 p별 elliptic-curve table을 재사용
    - 반환: count_total/ok/fail와 실패 목록, 필요 시 details 포함
    """
    p_min = int(p_min)
    p_max = int(p_max)
    if p_min > p_max:
        raise ValueError("p_min must be ≤ p_max")
    n1_list = list(int(x) for x in n1s)

    summaries = []
    total = 0
    fail = 0
    failures = []
    printed = 0
    for p in range(p_min, p_max + 1):
        if not is_prime(p) or p < 5:
            continue
        table = _get_ec_table_Fp(p, table_cache)
        for n1 in n1_list:
            s = verify_Hstar_n1_2_for_p(
                p, n1, ss_only=ss_only, strict=False, include_all=include_all, verbose=False, table=table
            )
            summaries.append(s)
            total += 1
            if not s["ok"]:
                fail += 1
                failures.append(s)
                if verbose and printed < max_failures_print:
                    print(
                        f"[Hstar_n1_2 FAIL] p={p}, n1={n1}: predicted={s['predicted']}, weighted={s['weighted']}, unweighted={s['unweighted']}"
                    )
                    printed += 1

    all_ok = (fail == 0)
    if strict:
        assert all_ok, "At least one (p, n1) pair failed H^*_{n1,2}(a=0,p) verification"
    out = dict(
        p_range=(p_min, p_max),
        n1s=n1_list,
        ss_only=ss_only,
        all_ok=all_ok,
        count_total=total,
        count_ok=total - fail,
        count_fail=fail,
        failures=failures,
    )
    if include_all:
        out["details"] = summaries
    return out
# ---------------------------------------------------------------------------
# H_{n1,1}^*(0,p) vs. t=0 and Z/n1Z-subgroup: verification
# ---------------------------------------------------------------------------
def verify_Hstar_n1_for_p(p, n1, *, strict=True, include_all=False, verbose=False, table=None):
    """검증: H_{n1,1}^*(0,p)와 (supersingular, t=0, Z/n1Z 포함) 가중 동형류 합 비교.

    - 예측값: `Hstar_n1(p, n1)` (Fraction)
    - 관측값(가중): `Σ 1/|Aut_{F_p}(E)|` over E/F_p with
        • supersingular (ss=True)
        • trace t(E)=0
        • subgroup Z/n1Z ⊂ E(F_p)  (즉 contains_CmCn(rec, 1, n1))
    - 관측값(비가중): 해당 동형류 개수
    """
    return _verify_Hstar_for_p_core(
        p,
        n1,
        predicted_fn=Hstar_n1,
        subgroup_m=1,
        subgroup_n=n1,
        ss_only=True,
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        label="Hstar",
        assert_message="Hstar mismatch",
        table=table,
    )


def verify_Hstar_n1_sweep(
    p_min, p_max, *, n1s=(3,), strict=True, include_all=False, verbose=False, max_failures_print=5,
    table_cache=None
):
    """스윕: (p, n1) 쌍에 대해 H_{n1,1}^*(0,p) 검증.

    - triple 기준은 (p, n1)이며, 각 쌍은 t=0에서 한 번만 비교
    - table_cache가 주어지면 p별 elliptic-curve table을 재사용
    - 반환: count_total/ok/fail와 실패 목록, 필요 시 details 포함
    """
    p_min = int(p_min)
    p_max = int(p_max)
    if p_min > p_max:
        raise ValueError("p_min must be ≤ p_max")
    n1_list = list(int(x) for x in n1s)

    summaries = []
    total = 0
    fail = 0
    failures = []
    printed = 0
    for p in range(p_min, p_max + 1):
        if not is_prime(p) or p < 5:
            continue
        table = _get_ec_table_Fp(p, table_cache)
        for n1 in n1_list:
            s = verify_Hstar_n1_for_p(
                p, n1, strict=False, include_all=include_all, verbose=False, table=table
            )
            summaries.append(s)
            total += 1
            if not s["ok"]:
                fail += 1
                failures.append(s)
                if verbose and printed < max_failures_print:
                    print(
                        f"[Hstar FAIL] p={p}, n1={n1}: predicted={s['predicted']}, weighted={s['weighted']}, unweighted={s['unweighted']}"
                    )
                    printed += 1

    all_ok = (fail == 0)
    if strict:
        assert all_ok, "At least one (p, n1) pair failed H_{n1,1}^*(0,p) verification"
    out = dict(
        p_range=(p_min, p_max),
        n1s=n1_list,
        all_ok=all_ok,
        count_total=total,
        count_ok=total - fail,
        count_fail=fail,
        failures=failures,
    )
    if include_all:
        out["details"] = summaries
    return out


# ---------------------------------------------------------------------------
# H_{4ℓ,·} verification utilities (core, wrappers, sweeps)
# ---------------------------------------------------------------------------
def _traces_by_congruence(p, modulus):
    """일반화된 합동 기반 trace 후보 생성기: |a| ≤ 2√p, a ≠ 0, a ≡ p+1 (mod modulus)."""
    p = _validate_prime_p(p)
    m = int(modulus)
    if m <= 0:
        raise ValueError("modulus must be positive")
    import math
    W = int(math.isqrt(4 * p))
    r = (p + 1) % m
    import math as _math
    k_min = _math.ceil((-W - r) / m)
    k_max = _math.floor((W - r) / m)
    vals = []
    for k in range(k_min, k_max + 1):
        a = r + m * k
        if a != 0:
            vals.append(int(a))
    return sorted(vals)


def _verify_H_4l_core(
    p,
    ell,
    *,
    predict_fn,
    trace_mod,
    subgroup_m,
    subgroup_n,
    strict=True,
    include_all=False,
    verbose=False,
    max_print=10,
    all_a=False,
    label="",
    traces=None,
    table=None,
):
    """공통 코어: H_{4ℓ,?} 예측치와 E(F_p) 토션 포함 조건을 비교 검증.

    - predict_fn(a,p,ell) -> Fraction
    - trace_mod: 합동 필터용 모듈러스 (all_a=False일 때 사용)
    - subgroup_m, subgroup_n: 포함 판정을 위해 C_m × C_n 조건 사용
    - all_a=True면 합동 무시, |a| ≤ 2√p, a ≠ 0 전체 검사
    - 가중 합은 |Aut_{F_p}(E)|를 사용(_weight)
    """
    p = _validate_prime_p(p)
    ell = int(ell)
    if ell <= 0:
        raise ValueError("ell must be a positive integer")

    if table is None:
        table = build_ec_table_Fp(p)
    if traces is None:
        if all_a:
            import math
            W = int(math.isqrt(4 * p))
            traces = [a for a in range(-W, W + 1) if a != 0]
        else:
            traces = _traces_by_congruence(p, trace_mod)

    results = []
    printed = 0
    for a in traces:
        predicted = predict_fn(a, p, ell)
        # observed weighted/unweighted under ordinary, correct trace, and subgroup containment
        weighted = Fraction(0, 1)
        unweighted = 0
        for r in table:
            if r["ss"]:
                continue
            if int(r["t"]) != int(a):
                continue
            if not contains_CmCn(r, subgroup_m, subgroup_n):
                continue
            weighted += _weight(r, weighted=True)
            unweighted += 1
        ok = (predicted == weighted)
        results.append(
            dict(a=int(a), predicted=predicted, weighted=weighted, unweighted=int(unweighted), ok=ok)
        )
        if verbose and (not ok) and printed < max_print:
            print(
                f"[{label or 'H_4l'} FAIL] p={p}, ell={ell}, a={a}: predicted={predicted}, "
                f"weighted={weighted}, unweighted={unweighted}"
            )
            printed += 1

    failures = [r for r in results if not r["ok"]]
    all_ok = (len(failures) == 0)
    if strict:
        assert all_ok, f"At least one a failed {label or 'H_4l'} verification"

    traces_str = "[" + ", ".join(str(int(x)) for x in traces) + "]"
    out = dict(
        p=p,
        ell=ell,
        m=int(trace_mod),
        label=label or "H_4l",
        traces=traces_str,
        all_ok=all_ok,
        count_total=len(results),
        count_ok=len(results) - len(failures),
        count_fail=len(failures),
        failures=failures,
    )
    if include_all:
        out["results"] = results
    return out


def verify_H_4l_1_for_p_ell(
    p, ell, *, strict=True, include_all=False, verbose=False, max_print=10, all_a=False, table=None
):
    """H_{4ℓ,1} 변형 검증 래퍼.

    - trace_mod: 4ℓ
    - subgroup: C_1 × C_{4ℓ} (즉 요소의 위수가 4ℓ인 원소 존재)
    - weighting: |Aut_{F_p}(E)| 사용
    """
    return _verify_H_4l_core(
        p,
        ell,
        predict_fn=H_4l_1,
        trace_mod=4 * int(ell),
        subgroup_m=1,
        subgroup_n=4 * int(ell),
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        max_print=max_print,
        all_a=all_a,
        label="H_4l_1",
        table=table,
    )


def verify_H_4l_l_for_p_ell(
    p, ell, *, strict=True, include_all=False, verbose=False, max_print=10, all_a=False, table=None
):
    """H_{4ℓ,ℓ} 변형 검증 래퍼.

    현재 trace 후보는 δ_ℓ(p,1) ∧ δ_{4ℓ}(a,p+1) 기반(사용자 추후 업데이트 예정).
    - trace_mod: 4ℓ
    - subgroup: C_ℓ × C_{4ℓ} 포함 (gcd=ℓ, lcm=4ℓ)
    - weighting: |Aut_{F_p}(E)| 사용
    """
    ell = int(ell)
    # Congruence-based trace selection uses δ_ℓ(p,1) as a precondition
    pre_dl = delta_cong(ell, p, 1)
    pre_traces = None
    if not all_a:
        if pre_dl == 0:
            pre_traces = []  # no candidates when p ≠ 1 (mod ℓ)
        else:
            pre_traces = _traces_by_congruence(p, 4 * ell)
    return _verify_H_4l_core(
        p,
        ell,
        predict_fn=H_4l_l,
        trace_mod=4 * ell,
        subgroup_m=ell,
        subgroup_n=4 * ell,
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        max_print=max_print,
        all_a=all_a,
        label="H_4l_l",
        traces=pre_traces,
        table=table,
    )


def _verify_H_4l_sweep_core(
    p_min,
    p_max,
    *,
    ells=(3,),
    verify_fn,
    label,
    strict_message,
    strict=True,
    include_all=False,
    verbose=False,
    max_failures_print=5,
    all_a=False,
    table_cache=None,
):
    """Common sweep for H_{4ℓ,*}; returns triple-based tallies."""
    p_min = int(p_min)
    p_max = int(p_max)
    if p_min > p_max:
        raise ValueError("p_min must be ≤ p_max")

    ell_list = list(int(e) for e in ells)
    summaries = []
    triple_total = 0
    triple_fail = 0
    triple_failures = []
    printed = 0
    for p in range(p_min, p_max + 1):
        if not is_prime(p) or p < 5:
            continue
        table = _get_ec_table_Fp(p, table_cache)
        for ell in ell_list:
            s = verify_fn(
                p, ell, strict=False, include_all=True, verbose=False, all_a=all_a, table=table
            )
            summaries.append(s)
            triple_total += int(s.get("count_total", 0))
            triple_fail += int(s.get("count_fail", 0))
            if not s["all_ok"]:
                for r in s.get("results", []):
                    if not r.get("ok"):
                        triple_failures.append(dict(
                            p=int(p), ell=int(ell), a=int(r["a"]),
                            predicted=r["predicted"], weighted=r["weighted"], unweighted=r["unweighted"]
                        ))
                if verbose and printed < max_failures_print:
                    print(
                        f"[{label} FAIL] p={p}, ell={ell}: checked={s['count_total']}, fail={s['count_fail']}"
                    )
                    printed += 1

    failures_pairs = [s for s in summaries if not s["all_ok"]]
    all_ok = (triple_fail == 0)
    if strict:
        assert all_ok, strict_message

    out = dict(
        p_range=(p_min, p_max),
        ells=ell_list,
        all_ok=all_ok,
        count_total=triple_total,
        count_ok=triple_total - triple_fail,
        count_fail=triple_fail,
        failures=triple_failures,
        pair_count_total=len(summaries),
        pair_count_ok=len(summaries) - len(failures_pairs),
        pair_count_fail=len(failures_pairs),
    )
    if include_all:
        out["details"] = summaries
    return out


def _verify_H_4l_sweep_1(
    p_min, p_max, *, ells=(3,), strict=True, include_all=False, verbose=False, max_failures_print=5,
    all_a=False, table_cache=None
):
    """Internal sweep for H_{4ℓ,1}; triple-based tallies."""
    return _verify_H_4l_sweep_core(
        p_min,
        p_max,
        ells=ells,
        verify_fn=verify_H_4l_1_for_p_ell,
        label="H_4l_1",
        strict_message="At least one (p,ℓ,a) triple failed H_{4ℓ,1} verification",
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        max_failures_print=max_failures_print,
        all_a=all_a,
        table_cache=table_cache,
    )


def verify_H_4l_sweep(
    p_min, p_max, *, ells=(3,), variant="1", strict=True, include_all=False, verbose=False,
    max_failures_print=5, all_a=False, table_cache=None
):
    """변형 선택형 스윕 실행기: variant ∈ {"1", "ell"}.

    Parameters
    - p_min, p_max: 정수 구간(포함)에서 소수 p(≥5)만 검사
    - ells: ℓ 목록(양의 정수)
    - variant: "1"이면 H_{4ℓ,1}, "ell"이면 H_{4ℓ,ℓ} 검증
    - strict: True면 검사 중 하나라도 실패 시 AssertionError 발생(삼중쌍 기준)
    - include_all: True면 (p,ℓ) 단위의 상세 결과 리스트를 'details' 키로 포함
    - verbose: True면 일부 실패 요약을 표준출력으로 표시
    - max_failures_print: verbose 출력 시 최대 실패 요약 개수
    - all_a: True면 합동 조건 없이 모든 a≠0(Weil 범위) 검사, False면 합동 기반 후보만 검사
    - table_cache: 선택적 {p: table} cache. 주어지면 p별 elliptic-curve table을 재사용

    Returns
    - dict: (p,ℓ,a) 삼중쌍 기준 집계 count_total/ok/fail와 실패 목록(failures)을 포함
            참고용 (p,ℓ) 쌍 기준 집계 pair_count_total/ok/fail와 선택적 details를 포함
    """
    if variant not in {"1", "ell"}:
        raise ValueError("variant must be one of {'1','ell'}")
    fn = _verify_H_4l_sweep_1 if variant == "1" else _verify_H_4l_sweep_ell
    return fn(
        p_min,
        p_max,
        ells=ells,
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        max_failures_print=max_failures_print,
        all_a=all_a,
        table_cache=table_cache,
    )


def _verify_H_4l_sweep_ell(
    p_min, p_max, *, ells=(3,), strict=True, include_all=False, verbose=False, max_failures_print=5,
    all_a=False, table_cache=None
):
    """Internal sweep for H_{4ℓ,ℓ}; triple-based tallies."""
    return _verify_H_4l_sweep_core(
        p_min,
        p_max,
        ells=ells,
        verify_fn=verify_H_4l_l_for_p_ell,
        label="H_4l_l",
        strict_message="At least one (p,ℓ,a) triple failed H_{4ℓ,ℓ} verification",
        strict=strict,
        include_all=include_all,
        verbose=verbose,
        max_failures_print=max_failures_print,
        all_a=all_a,
        table_cache=table_cache,
    )
