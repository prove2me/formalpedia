-- Prove2me | Theorems.hex_14.hex_e7.Thm_QuadraturePeanoGrussEuler_fejer_beta22_bullen_bernstein_nonneg
-- name    : QuadraturePeanoGrussEuler.fejer_beta22_bullen_bernstein_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:18:14.054341+00:00
-- url     : https://prove2.me/theorems/14e7e3b8-0f84-53be-8070-977c1c39bb03
-- title:
--   Fejer beta22 bullen bernstein nonneg: **Theorem 23** (`fejer_beta22_bullen_bernstein_nonneg`):
-- statement:
--   **Theorem 23** (`fejer_beta22_bullen_bernstein_nonneg`):
--       Exact homogeneous degree-4 Bernstein positivity certificate for the Beta`(2,2)`
--       (`w(t) = 6t(1-t)`) weighted Fejer-Bullen Peano kernel `t/4 - W_2(t)` on `[0, 1/2]`
--       (`W_2(t) = t^3 - t^4/2`, `t = y/(2*(x + y))`, `x, y ≥ 0`):
--       `32*(x + y)^4 * (t/4 - W_2(t)) = 4 x^3 y + 12 x^2 y^2 + 8 x y^3 + y^4 ≥ 0`,
--       together with `W_2(t) = t^3*(2 - t)/2 ≥ 0`, certifying `M(f) ≤ ∫_0^1 w f ≤ B(f) ≤ T(f)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuadraturePeanoGrussEuler.fejer_beta22_bullen_bernstein_nonneg` from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L989-L1006

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.fejer_beta22_bullen_bernstein_nonneg (x y p q : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ q) :
    4 * y * (x + y) ^ 3 - 4 * y ^ 3 * (x + y) + y ^ 4
      = 4 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3 + y ^ 4 ∧
    0 ≤ 4 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3 + y ^ 4 ∧
    0 ≤ p ^ 3 * (2 * q - p) := by sorry
