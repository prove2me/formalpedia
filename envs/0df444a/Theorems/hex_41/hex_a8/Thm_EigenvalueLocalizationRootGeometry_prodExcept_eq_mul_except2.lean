-- Prove2me | Theorems.hex_41.hex_a8.Thm_EigenvalueLocalizationRootGeometry_prodExcept_eq_mul_except2
-- name    : EigenvalueLocalizationRootGeometry.prodExcept_eq_mul_except2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:12.278434+00:00
-- url     : https://prove2.me/theorems/41a85f23-69ae-51b7-83ab-ac4159d19764
-- title:
--   Prod Except eq mul except2 (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.prodExcept_eq_mul_except2` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1503-L1515

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.prodExcept_eq_mul_except2 (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x i n = x j * prodExcept2 x i j n := by sorry
