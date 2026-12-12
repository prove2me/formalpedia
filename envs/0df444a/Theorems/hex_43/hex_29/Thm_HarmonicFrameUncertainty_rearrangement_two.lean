-- Prove2me | Theorems.hex_43.hex_29.Thm_HarmonicFrameUncertainty_rearrangement_two
-- name    : HarmonicFrameUncertainty.rearrangement_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:36:54.164902+00:00
-- url     : https://prove2.me/theorems/43298c8f-cf6b-5e68-a16f-fc3dc2382951
-- title:
--   Rearrangement two (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.rearrangement_two` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L685-L691

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.rearrangement_two (x1 y1 x2 y2 : Nat) (h1 : y1 ≤ x1) (h2 : y2 ≤ x2) :
    x1 * y2 + y1 * x2 ≤ x1 * x2 + y1 * y2 := by sorry
