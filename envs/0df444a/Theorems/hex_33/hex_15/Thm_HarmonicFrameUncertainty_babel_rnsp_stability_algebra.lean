-- Prove2me | Theorems.hex_33.hex_15.Thm_HarmonicFrameUncertainty_babel_rnsp_stability_algebra
-- name    : HarmonicFrameUncertainty.babel_rnsp_stability_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:36.278963+00:00
-- url     : https://prove2.me/theorems/33158a9d-a442-5fd0-b175-139da8a1a741
-- title:
--   Babel rnsp stability algebra: **Theorem 18 (Exact Algebraic Core of Robust NSP / Noisy l^1-SOCP Recovery, Theorem 4.1(b)).**
-- statement:
--   **Theorem 18 (Exact Algebraic Core of Robust NSP / Noisy l^1-SOCP Recovery, Theorem 4.1(b)).**
--   With cleared denominator `D > 0` (encoding `gamma = g / D < 1`), if
--     `D * hS <= g * hSc + 2 * D * tauEta`  and  `hSc <= hS + 2 * tail`,
--   then `(D - g) * (hS + hSc) <= 2 * (D + g) * tail + 4 * D * tauEta`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.babel_rnsp_stability_algebra` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1241-L1269

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.babel_rnsp_stability_algebra (D g hS hSc tail tauEta : Int)
    (hg : 0 ≤ g) (hlt : g < D)
    (hrnsp : D * hS ≤ g * hSc + 2 * D * tauEta)
    (hcone : hSc ≤ hS + 2 * tail) :
    (D - g) * (hS + hSc) ≤ 2 * (D + g) * tail + 4 * D * tauEta := by sorry
