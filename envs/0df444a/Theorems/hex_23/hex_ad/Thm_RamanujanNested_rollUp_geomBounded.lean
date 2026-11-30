-- Prove2me | Theorems.hex_23.hex_ad.Thm_RamanujanNested_rollUp_geomBounded
-- name    : RamanujanNested.rollUp_geomBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:04.4741+00:00
-- url     : https://prove2.me/theorems/23ad22c2-3bd9-5026-9276-c26f875c700b
-- title:
--   Ramanujan Nested: roll Up geom Bounded
-- statement:
--   **Geometric moving-ceiling boundedness.** Generalizes `Bounds.lean`'s
--   FIXED ceiling to coefficients that grow geometrically instead of staying
--   below a constant. If `b k ≤ r^(i+k)` for all `k` (the "shifted by `i`" growth
--   bound), `r > 1`, `A ≥ 0`, and `A` is large enough relative to `r`
--   (`1 ≤ A*(A - r^2)`), then `rollUp b T d ≤ A * r^i` — a bound that does NOT
--   grow with the truncation depth `d`, only with the starting shift `i`.
--   Quantifying `i` (and hence the coefficient function `b`) inside the induction
--   is the same device `UnboundedChain.lean` uses for the linear family; here the
--   moving ceiling is `A*r^i` rather than `N+1`, and — unlike that file — it
--   closes to a genuine fixed constant `A*r^0 = A` at the top level `i = 0`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L138-L188
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L138-L188

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.rollUp_geomBounded {r A : ℝ} (hr : 1 < r) (hA : 0 ≤ A) (hAr : 1 ≤ A * (A - r ^ 2)) :
    ∀ (d i : ℕ) (b : ℕ → ℝ) (T : ℝ),
      (∀ k, 0 ≤ b k) → (∀ k, b k ≤ r ^ (i + k)) → 0 ≤ T → T ≤ A * r ^ i →
      0 ≤ rollUp b T d ∧ rollUp b T d ≤ A * r ^ i := by sorry
