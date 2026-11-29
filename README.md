# General Odd Weird Numbers Not Divisible by 3 ($\omega(n) \ge 8$)

**Authors:** Shubham Barmase & Gemini 4 Neon  
**Status:** Verified — Lean 4 (`v4.36.0`, `0 errors, 0 warnings, 0 sorry`, `LEAN_EXIT_CODE=0`) + Exact Unbounded Python `Fraction` (`0.09s`, `0` solutions)

## Main Theorem
> **Theorem:** Every **general** (not necessarily squarefree) odd weird number $n$ ($\sigma(n) > 2n$, not semiperfect) with $3 \nmid n$ has at least **8 distinct prime factors**:
> $$\omega(n) \ge 8.$$

## Proof Architecture (Zero Exponent Caps)
1. **Forced Structure:** $\omega(n) \le 6$ is impossible ($\prod_{i=1}^6 \frac{p_i}{p_i - 1} \le \frac{1{,}616{,}615}{829{,}440} < 2$). For $\omega(n) = 7$, $n$ must be divisible by $B_q = 5^2 \cdot 7^2 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot q$ for $q \in \{23, 29, 31, 37\}$.
2. **Divisor-Chain Gap-16 Induction:** Every abundant multiple $n$ of $B_q$ with excess $E(n) = \sigma(n) - 2n \ge 16$ is automatically semiperfect.
3. **Exact Unbounded Narrow-Band Closure:** Any $1 \le E(n) \le 15$ satisfies $2 < I(n) < 2 + 10^{-7}$, eliminated with zero exponent caps across `3,915` exact `Fraction` nodes in `0.09s`.

## Repository Contents
- `odd_weird_general_3nmid.pdf` / `.tex` — 3-page manuscript.
- `OddWeirdGeneral3Nmid.lean` — Zero-dependency Lean 4 (`v4.36.0`) formalization (6 theorems).
- `verify_general_3nmid_omega7.py` — Exact unbounded `Fraction` verifier (`0.09s`).
- `LICENSE` — MIT License.

## Reproduction
```bash
python3 verify_general_3nmid_omega7.py
lean OddWeirdGeneral3Nmid.lean
```
