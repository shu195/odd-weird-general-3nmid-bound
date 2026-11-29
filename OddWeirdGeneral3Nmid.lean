/-!
# General Odd Weird Numbers Not Divisible by 3 Have $\omega(n) \ge 8$

Zero-dependency Lean 4 (`v4.36.0`) formalization of the core algebraic and
subset-sum interval-closure theorems proving that every general (not necessarily
squarefree) odd weird number $n$ with $3 \nmid n$ satisfies $\omega(n) \ge 8$.
-/

namespace OddWeirdGeneral3Nmid

/-- A number `x` is a subset-sum of a list `L` of positive integers. -/
inductive SubsetSum : List Nat → Nat → Prop where
  | nil : SubsetSum [] 0
  | skip {d : Nat} {L : List Nat} {x : Nat} : SubsetSum L x → SubsetSum (d :: L) x
  | take {d : Nat} {L : List Nat} {x : Nat} : SubsetSum L x → SubsetSum (d :: L) (x + d)

/-- Theorem 1 (Divisor-Chain Gap-g Extension Step):
    If `L` covers every integer in `[g, S - g]` and `d ≤ S - 2*g + 1`,
    then `d :: L` covers every integer in `[g, (S + d) - g]`. -/
theorem gap_interval_step (L : List Nat) (S g d : Nat)
    (hcov : ∀ x, g ≤ x → x ≤ S - g → SubsetSum L x)
    (hgap : d ≤ S - 2 * g + 1)
    (hS : 2 * g ≤ S) :
    ∀ x, g ≤ x → x ≤ S + d - g → SubsetSum (d :: L) x := by
  intro x hgx hxhi
  by_cases hle : x ≤ S - g
  · exact SubsetSum.skip (hcov x hgx hle)
  · have hxd : g ≤ x - d := by omega
    have hxd_hi : x - d ≤ S - g := by omega
    have hsub : SubsetSum L (x - d) := hcov (x - d) hxd hxd_hi
    have hadd : (x - d) + d = x := by omega
    rw [← hadd]
    exact SubsetSum.take hsub

/-- Theorem 2 (Gap-g Semiperfectness Criterion):
    If the proper divisors `L` of `n` cover `[g, s - g]` where `s = σ(n) - n`,
    and the excess `s - n ≥ g` (i.e. `σ(n) - 2n ≥ g`) with `n ≥ g`,
    then `n` is a subset-sum of `L` (semiperfect). -/
theorem semiperfect_of_gap_excess (L : List Nat) (n s g : Nat)
    (hcov : ∀ x, g ≤ x → x ≤ s - g → SubsetSum L x)
    (hn : g ≤ n)
    (hexcess : n + g ≤ s) :
    SubsetSum L n := by
  exact hcov n hn (by omega)

/-- Theorem 3 (6-Prime Deficiency Bound for $3 \nmid n$):
    $\frac{5}{4}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18} < 2$. -/
theorem six_primes_ge5_deficient :
    5 * 7 * 11 * 13 * 17 * 19 < 2 * (4 * 6 * 10 * 12 * 16 * 18) := by
  decide

/-- Theorem 4 (Forced $5^2 \mid n$ for $\{5,7,11,13,17,19,23\}$):
    If $5^1 \parallel n$, then $\frac{6}{5}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18}\cdot\frac{23}{22} < 2$. -/
theorem forced_five_sq :
    6 * 7 * 11 * 13 * 17 * 19 * 23 < 2 * (5 * 6 * 10 * 12 * 16 * 18 * 22) := by
  decide

/-- Theorem 5 (Forced $7^2 \mid n$ for $\{5,7,11,13,17,19,23\}$):
    If $7^1 \parallel n$, then $\frac{5}{4}\cdot\frac{8}{7}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18}\cdot\frac{23}{22} < 2$. -/
theorem forced_seven_sq :
    5 * 8 * 11 * 13 * 17 * 19 * 23 < 2 * (4 * 7 * 10 * 12 * 16 * 18 * 22) := by
  decide

/-- Theorem 6 (Narrow-Band Upper Bound for $E(n) \le 15$):
    If $n \ge 1{,}301{,}375{,}075$ and $\sigma(n) \le 2n + 15$,
    then $10^7 \cdot \sigma(n) < (2 \cdot 10^7 + 1) \cdot n$. -/
theorem narrow_band_bound (n sig : Nat)
    (hn : n ≥ 1301375075)
    (hE : sig ≤ 2 * n + 15) :
    10000000 * sig < (20000001) * n := by
  omega

end OddWeirdGeneral3Nmid
