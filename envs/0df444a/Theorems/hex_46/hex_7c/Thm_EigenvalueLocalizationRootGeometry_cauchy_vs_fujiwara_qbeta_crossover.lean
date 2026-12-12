-- Prove2me | Theorems.hex_46.hex_7c.Thm_EigenvalueLocalizationRootGeometry_cauchy_vs_fujiwara_qbeta_crossover
-- name    : EigenvalueLocalizationRootGeometry.cauchy_vs_fujiwara_qbeta_crossover
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:01:59.453598+00:00
-- url     : https://prove2.me/theorems/467c9272-c64e-5eac-bd07-f76b59f8fcea
-- title:
--   Cauchy vs fujiwara qbeta crossover: **Theorem 21** (`cauchy_vs_fujiwara_qbeta_crossover`):
-- statement:
--   **Theorem 21** (`cauchy_vs_fujiwara_qbeta_crossover`):
--       Exact parametric crossover theorem for `Q_β(z) = z^4 - β z^3 - 1` across ALL nonnegative
--       rational parameters `β = p / q` (`0 ≤ p`, `0 < q`), cleared by `q^4`:
--       (i) Fujiwara strictly wins on `[0, 1)`: `p < q → q^4 * R_F^4 < (q * R_C)^4`;
--       (ii) Exact crossover at `β* = 1`: `p = q → q^4 * R_F^4 = (q * R_C)^4 = 16 * q^4`;
--       (iii) Cauchy strictly wins on `(1, ∞)`: `q < p → (q * R_C)^4 < q^4 * R_F^4`,
--             via the exact positive factorization
--             `16*p^4 - (q + p)^4 = (p - q)*(15*p^3 + 11*p^2*q + 5*p*q^2 + q^3) > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.cauchy_vs_fujiwara_qbeta_crossover` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1252-L1318

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.cauchy_vs_fujiwara_qbeta_crossover (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    (p < q → fujiwaraQBetaPow4Num p q < cauchyQBetaNum p q ^ 4) ∧
    (p = q → fujiwaraQBetaPow4Num p q = cauchyQBetaNum p q ^ 4) ∧
    (q < p → cauchyQBetaNum p q ^ 4 < fujiwaraQBetaPow4Num p q) := by sorry
