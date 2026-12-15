-- Prove2me | Theorems.hex_04.hex_64.Thm_BoundedPrimeGap_zhangError_split_small_large
-- name    : BoundedPrimeGap.zhangError_split_small_large
-- status  : Proved
-- author  : @amenyxia
-- created : 2026-12-15T14:37:52.745942+00:00
-- url     : https://prove2.me/theorems/0464fdc4-b802-536f-8669-65b49960a674
-- title:
--   c9 L01: split error sum into small/large modulus parts
-- statement:
--   c9 L01: split error sum into small/large modulus parts
-- source:
--   orchestrator inline-publish

import Mathlib

-- inlined local definitions (platform Def modules are empty shells)
/-- Paper §2, after (2.2): C_i(d) = { c : 1 <= c <= d, (c,d)=1,
    P(c-h_i) == 0 (mod d) }.  The last condition is written as the integer
    divisibility d | prod_j (c + h_j - h_i), which is P(c-h_i).  Taking
    c in range d already encodes 1 <= c <= d up to the representative c=d,
    which is coprime to d only when d=1 (a harmless boundary case). -/
def zhangCi (d : ℕ) {k : ℕ} (h : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range d).filter (fun c =>
    c.Coprime d ∧ ((d : ℤ) ∣ ∏ j : Fin k, ((c : ℤ) + (h j : ℤ) - (h i : ℤ))))

/-- Paper §2: theta(n) = log n if n is prime, 0 otherwise. -/
noncomputable def zhangTheta (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

/-- Paper §2: varpi = 1/1168, the exponent in D = x^{1/4+varpi}. -/
noncomputable def zhangVarpi : ℝ := (1 : ℝ) / 1168

/-- Paper (2.13): x_1 = x^{3/8+8ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX1 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((3 : ℝ) / 8 + 8 * ((1 : ℝ) / 1168))

/-- Paper (2.13): x_2 = x^{1/2−4ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX2 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 2 - 4 * ((1 : ℝ) / 1168))

/-- The discrepancy of von Mangoldt's function on [x,2x) in the residue class a mod q. -/
noncomputable def Δ (x q a : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2*x), if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0)
    - (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ Finset.Ico x (2*x), if n.Coprime q then ArithmeticFunction.vonMangoldt n else 0)

/-- Paper (2.5): D = x^{1/4+varpi}. -/
noncomputable def zhangD (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 4 + zhangVarpi)

/-- Zhang (2.4): Δ(γ; d, c) = Σ_{n∼x, n≡c (d)} γ(n) − (1/φ(d)) Σ_{n∼x,(n,d)=1} γ(n). -/
noncomputable def zhangDelta (x d c : ℕ) (γ : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then γ n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then γ n else 0)

/-- Paper §2: Delta(gamma; d,c) = sum_{n~x, n=c(d)} gamma(n)
    - (1/phi(d)) sum_{n~x, (n,d)=1} gamma(n). -/
noncomputable def zhangDisc (x d c : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then zhangTheta n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then zhangTheta n else 0)

/-- Paper (2.9): P = product of the primes p < D_1 = x^{varpi}. -/
noncomputable def zhangP (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range x).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x : ℝ) ^ zhangVarpi), p

/-- Zhang (2.7) / (6.2): the deviation sum over d | P(x), d < D_2, c ∈ C_i(d).
    With γ = θ this is the error bounded by Theorem 2. -/
noncomputable def zhangDeltaSum {k : ℕ} (x : ℕ) (h : Fin k → ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ i : Fin k,
    ∑ d ∈ (Nat.divisors (zhangP x)).filter
        (fun d : ℕ => (d : ℝ) < (zhangD x) ^ (2 : ℕ)),
      ∑ c ∈ zhangCi d h i, |zhangDelta x d c γ|

/-- Paper (2.7), with the Lambda-to-theta replacement of §6.  This is the
    error which Theorem 2 of the paper bounds. -/
noncomputable def zhangError (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k,
    ∑ d ∈ (Nat.divisors (zhangP x)).filter (fun d : ℕ => (d : ℝ) < (zhangD x) ^ 2),
      ∑ c ∈ zhangCi d h i, |zhangDisc x d c|

open Filter
open Topology

set_option maxHeartbeats 2000000

namespace BoundedPrimeGap

/- L01 (algebraic split): `zhangError x h`, summed over moduli
    `d ∣ zhangP x` with `(d:ℝ) < (zhangD x)^2`, splits exactly at
    the lower Type I/II scale `zhangX1 x = x^{3/8+8ϖ}` into a
    small-modulus part (`d < X1`, the Bombieri–Vinogradov regime) and a
    large-modulus part (`X1 ≤ d < (zhangD x)^2 = x^{1/2+2ϖ}`, the
    Vaughan/Type-I/II/III regime of Zhang §6).

    REPAIR NOTE (2026-12-15, platform-original Defs restored): the previous
    version of this file capped the large range at `zhangX2 x`.  Under the
    new bodies `zhangX2 x = x^{1/2-4ϖ}` while `zhangError`'s filter is
    `(d:ℝ) < (zhangD x)^2 = x^{1/2+2ϖ}` (with `zhangD x = x^{1/4+ϖ}`), so
    `zhangX2 x < (zhangD x)^2` and the old statement was FALSE (the
    `[X2, D²)` gap of moduli was on the left but not the right).  The
    statement is repaired by capping the large filter at `(zhangD x)^2`,
    which matches `zhangError` and `zhangDeltaSum` exactly.  Downstream
    files that state the large range with `zhangX2 x` (assembly.lean's
    `hsplit`/`hwit`, L03.lean) must be updated to `(zhangD x)^2` for the
    `linarith` chain to go through.

    Proof: `Finset.sum_filter` plus trichotomy on `(d:ℝ) < X1`.

    Skeleton plan:
    1. `zhangX1_le_D2`: for every `x : ℕ`, `zhangX1 x ≤ (zhangD x)^2`
       (x = 0: both sides 0; x ≥ 1: rpow monotone in the exponent,
       3/8 + 8/1168 ≤ 2*(1/4 + 1/1168)).
    2. Unfold `zhangError`; pull the `+` out of the `i`-sums
       (`Finset.sum_add_distrib`).
    3. Pointwise in `i`: the divisor filter `(d:ℝ) < (zhangD x)^2`
       equals the union of the `d < X1` filter and the
       `X1 ≤ d ∧ d < (zhangD x)^2` filter (trichotomy, using step 1 for
       the `d < X1 ⇒ d < D²` direction); the two pieces are disjoint;
       close with `Finset.sum_union`. -/

private lemma zhangX1_le_D2 (x : ℕ) : zhangX1 x ≤ (zhangD x) ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [zhangX1, zhangD, zhangVarpi]
    norm_num
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
    have hpos : (0 : ℝ) < (x : ℝ) := by positivity
    simp only [zhangX1, zhangD, zhangVarpi]
    rw [pow_two, ← Real.rpow_add hpos]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    norm_num

theorem zhangError_split_small_large (h : Fin 3500000 → ℕ) (x : ℕ) :
    zhangError x h =
      (∑ i : Fin 3500000,
          ∑ d ∈ (Nat.divisors (zhangP x)).filter (fun d : ℕ => (d : ℝ) < zhangX1 x),
            ∑ c ∈ zhangCi d h i, |zhangDisc x d c|) +
        ∑ i : Fin 3500000,
          ∑ d ∈ (Nat.divisors (zhangP x)).filter
              (fun d : ℕ => zhangX1 x ≤ (d : ℝ) ∧ (d : ℝ) < (zhangD x) ^ 2),
            ∑ c ∈ zhangCi d h i, |zhangDisc x d c| := by sorry
