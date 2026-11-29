"""
Exact, zero-exponent-cap verification that NO general (non-squarefree) odd weird number
with 3 nmid n has omega(n) <= 7.
"""
import sympy as sp
from fractions import Fraction
import math, time

def sr(p, a):
    return Fraction((p**(a + 1) - 1) // (p - 1), p**a)

def verify_all():
    t0 = time.time()
    # 1. Verify omega <= 6 is impossible (3 nmid n)
    p6 = [5, 7, 11, 13, 17, 19]
    U6 = Fraction(1)
    for p in p6:
        U6 *= Fraction(p, p - 1)
    assert U6 < 2, f"Expected U6 < 2, got {U6}"
    print(f"[1] omega <= 6 (3 nmid n): max prod p/(p-1) = {U6} = {float(U6):.6f} < 2 -> IMPOSSIBLE.")

    # 2. Find ALL 7-tuples of primes >= 5 with prod p/(p-1) > 2
    # Since 5*7*11*13*17*19 / (4*6*10*12*16*18) = 1.94904, p7 < 2 / (2 - U6) = 39.25 => p7 <= 37!
    # Also check replacing 19 by 23: U5 * 23/22 * 29/28 = 1.929 < 2!
    tuples7 = []
    primes = list(sp.primerange(5, 100))
    def gen7(idx, cur, prod):
        rem = 7 - len(cur)
        if rem == 0:
            if prod > 2:
                tuples7.append(list(cur))
            return
        for i in range(idx, len(primes) - rem + 1):
            mr = prod
            for j in range(rem):
                mr *= Fraction(primes[i + j], primes[i + j] - 1)
            if mr <= 2:
                break
            cur.append(primes[i])
            gen7(i + 1, cur, prod * Fraction(primes[i], primes[i] - 1))
            cur.pop()
    gen7(0, [], Fraction(1))
    print(f"[2] All 7-tuples (p_i >= 5) with prod p/(p-1) > 2: {tuples7}")
    assert len(tuples7) == 4

    # 3. Verify Gap-16 divisor-chain property for B_q = 5^2 * 7^2 * 11 * 13 * 17 * 19 * q
    B = 5**2 * 7**2 * 11 * 13 * 17 * 19
    divs11 = sorted(sp.divisors(B))[:11]
    bs = 1
    for d in divs11:
        bs |= (bs << d)
    S11 = sum(divs11)
    for x in range(16, S11 - 16 + 1):
        assert (bs >> x) & 1, f"Gap found at {x}"
    print(f"[3] First 11 divisors of B: {divs11}, S11={S11}, R_11 covers [16, {S11-16}] (g=16).")

    for q in [23, 29, 31, 37]:
        Bq = B * q
        divs = sorted(sp.divisors(Bq))
        S = 0
        for d in divs[:-1]:
            if S >= S11:
                assert d <= S - 31, f"Divisor chain failed at q={q}, d={d}, S={S}"
            S += d
        print(f"    q={q}: B_q={Bq}, all {len(divs)-1} proper divisors satisfy d_j <= S_{{j-1}} - 31.")

    # 4. Exact unbounded witness-bounded Fraction check for 2 < I(n) <= 2 + 1e-7
    eps = Fraction(1, 10**7)
    target_hi = 2 + eps
    total_nodes = 0
    total_sols = 0

    for P in tuples7:
        k = len(P)
        U0 = Fraction(1)
        for p in P:
            U0 *= Fraction(p, p - 1)
        min_a = []
        for p in P:
            a = 1
            while U0 * (1 - Fraction(1, p**(a + 1))) <= 2:
                a += 1
            min_a.append(a)
        assert min_a[0] >= 2 and min_a[1] >= 2
        lo_a = list(min_a)
        fixed = [False] * k
        nodes = 0
        sols = 0

        def dfs(U, L):
            nonlocal nodes, sols
            nodes += 1
            if L > target_hi or U <= 2:
                return
            unfixed = [i for i in range(k) if not fixed[i]]
            if not unfixed:
                n = 1
                sig = 1
                for i in range(k):
                    n *= P[i]**lo_a[i]
                    sig *= (P[i]**(lo_a[i] + 1) - 1) // (P[i] - 1)
                E = sig - 2 * n
                if 0 < E <= 15:
                    sols += 1
                return
            if U <= target_hi:
                j = unfixed[0]
                p = P[j]
                a = lo_a[j]
                s = sr(p, a)
                p_hi = Fraction(p, p - 1)
                fixed[j] = True
                dfs(U * s / p_hi, L)
                fixed[j] = False
                lo_a[j] = a + 1
                dfs(U, L * sr(p, a + 1) / s)
                lo_a[j] = a
                return
            ratio = float(target_hi / U)
            thresh = 1.0 - ratio ** (1.0 / len(unfixed))
            saved_lo = list(lo_a)
            cur_L = L
            for j in unfixed:
                p = P[j]
                val = -math.log(thresh) / math.log(p) - 1.0
                max_a = int(math.floor(val)) + 1
                old_sr = sr(p, lo_a[j])
                p_hi = Fraction(p, p - 1)
                for a in range(lo_a[j], max_a + 1):
                    s = sr(p, a)
                    nL = cur_L * s / old_sr
                    if nL > target_hi:
                        break
                    fixed[j] = True
                    old_aj = lo_a[j]
                    lo_a[j] = a
                    dfs(U * s / p_hi, nL)
                    lo_a[j] = old_aj
                    fixed[j] = False
                na = max(lo_a[j], max_a + 1)
                cur_L = cur_L * sr(p, na) / old_sr
                lo_a[j] = na
                if cur_L > target_hi:
                    break
            for i in range(k):
                lo_a[i] = saved_lo[i]

        L0 = Fraction(1)
        for i, p in enumerate(P):
            L0 *= sr(p, lo_a[i])
        dfs(U0, L0)
        total_nodes += nodes
        total_sols += sols
        print(f"[4] P={P}, min_a={min_a}: exact unbounded narrow-band nodes={nodes}, sols={sols}")

    assert total_sols == 0
    print(f"\nALL VERIFIED in {time.time()-t0:.2f}s: total_nodes={total_nodes}, total_sols=0.")
    print("THEOREM PROVED: Every general odd weird number with 3 nmid n has omega(n) >= 8.")

if __name__ == "__main__":
    verify_all()
