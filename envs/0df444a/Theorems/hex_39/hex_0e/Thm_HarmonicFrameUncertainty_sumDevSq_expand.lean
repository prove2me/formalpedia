-- Prove2me | Theorems.hex_39.hex_0e.Thm_HarmonicFrameUncertainty_sumDevSq_expand
-- name    : HarmonicFrameUncertainty.sumDevSq_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:36:40.004421+00:00
-- url     : https://prove2.me/theorems/390e2474-18b8-5e7c-b33d-e05a4679bad6
-- title:
--   Sum Dev Sq expand (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.sumDevSq_expand` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L136-L169

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.sumDevSq_expand (m s : Int) :
    ∀ xs : List Int,
      sumDevSq m s xs =
        m * m * sumSq xs - 2 * m * s * sumLin xs + (xs.length : Int) * (s * s) := by sorry
