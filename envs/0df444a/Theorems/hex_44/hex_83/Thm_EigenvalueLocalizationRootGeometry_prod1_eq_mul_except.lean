-- Prove2me | Theorems.hex_44.hex_83.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_mul_except
-- name    : EigenvalueLocalizationRootGeometry.prod1_eq_mul_except
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:05.655338+00:00
-- url     : https://prove2.me/theorems/4483347f-4f90-54f3-b655-1cb4c93c7bdb
-- title:
--   Prod1 eq mul except (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.prod1_eq_mul_except` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1483-L1491

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.prod1_eq_mul_except (x : Nat → Int) (i : Nat) :
    ∀ m : Nat, 1 ≤ i → i ≤ m → prod1 x m = x i * prodExcept x i m := by sorry
