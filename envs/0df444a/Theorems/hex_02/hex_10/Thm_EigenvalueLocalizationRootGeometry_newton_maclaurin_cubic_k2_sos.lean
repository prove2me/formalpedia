-- Prove2me | Theorems.hex_02.hex_10.Thm_EigenvalueLocalizationRootGeometry_newton_maclaurin_cubic_k2_sos
-- name    : EigenvalueLocalizationRootGeometry.newton_maclaurin_cubic_k2_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:22.723466+00:00
-- url     : https://prove2.me/theorems/02100cbb-757a-5556-a1cf-48173496450a
-- title:
--   Newton maclaurin cubic k2 sos: **Theorem 25** (`newton_maclaurin_cubic_k2_sos`):
-- statement:
--   **Theorem 25** (`newton_maclaurin_cubic_k2_sos`):
--       Exact cubic (`N = 3`) Newton-Maclaurin `k = 2` 3-square SOS identity for ALL real roots
--       `r₁, r₂, r₃ : Int` (positive, zero, or negative):
--       `2 * (e₂^2 - 3 * e₁ * e₃) = r₁^2*(r₂ - r₃)^2 + r₂^2*(r₃ - r₁)^2 + r₃^2*(r₁ - r₂)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.newton_maclaurin_cubic_k2_sos` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1608-L1625

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.newton_maclaurin_cubic_k2_sos (r₁ r₂ r₃ : Int) :
    let e₁ := r₁ + r₂ + r₃;
    let e₂ := r₁ * r₂ + r₂ * r₃ + r₃ * r₁;
    let e₃ := r₁ * r₂ * r₃;
    2 * (e₂ ^ 2 - 3 * e₁ * e₃)
      = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 ∧
    3 * e₁ * e₃ ≤ e₂ ^ 2 := by sorry
