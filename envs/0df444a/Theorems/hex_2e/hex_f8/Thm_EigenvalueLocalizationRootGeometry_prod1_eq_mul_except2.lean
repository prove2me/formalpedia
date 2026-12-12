-- Prove2me | Theorems.hex_2e.hex_f8.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_mul_except2
-- name    : EigenvalueLocalizationRootGeometry.prod1_eq_mul_except2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:58.005365+00:00
-- url     : https://prove2.me/theorems/2ef8a642-7801-5554-a862-f811d57b364b
-- title:
--   Prod1 eq mul except2 (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.prod1_eq_mul_except2` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1532-L1537

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.prod1_eq_mul_except2 (x : Nat → Int) (i j : Nat) (hij : i < j) (n : Nat)
    (hi1 : 1 ≤ i) (hjn : j ≤ n) :
    prod1 x n = x i * x j * prodExcept2 x i j n := by sorry
