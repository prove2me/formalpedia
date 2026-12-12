-- Prove2me | Theorems.hex_2e.hex_d5.Thm_HarmonicFrameUncertainty_geomSum_pair_bound
-- name    : HarmonicFrameUncertainty.geomSum_pair_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:39:02.555287+00:00
-- url     : https://prove2.me/theorems/2ed51ce5-613b-5efb-b15c-edceb370b6d2
-- title:
--   Geom Sum pair bound (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.geomSum_pair_bound` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L715-L755

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.geomSum_pair_bound (a b : Nat) (hba : b ≤ a) :
    ∀ n : Nat, 2 * geomSum a b n ≤ (n + 1) * (a ^ n + b ^ n) := by sorry
