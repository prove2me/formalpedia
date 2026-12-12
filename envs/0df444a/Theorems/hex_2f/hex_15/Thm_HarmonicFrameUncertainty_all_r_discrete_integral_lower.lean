-- Prove2me | Theorems.hex_2f.hex_15.Thm_HarmonicFrameUncertainty_all_r_discrete_integral_lower
-- name    : HarmonicFrameUncertainty.all_r_discrete_integral_lower
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:39:31.867354+00:00
-- url     : https://prove2.me/theorems/2f15d400-cfab-5cb1-b78e-aef78ba33cbb
-- title:
--   All r discrete integral lower: **Theorem 10 (Universal All-r, All-M Discrete Integral Lower Bound, Theorem 3.1(a)).**
-- statement:
--   **Theorem 10 (Universal All-r, All-M Discrete Integral Lower Bound, Theorem 3.1(a)).**
--   For EVERY integer `r >= 1` and EVERY `M >= 0`,
--     `2 * M^(2*r+1) + (2*r+1) * M^(2*r) <= 2 * (2*r+1) * sum_{k=1}^M k^(2*r)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.all_r_discrete_integral_lower` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L757-L784

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.all_r_discrete_integral_lower (r : Nat) (hr : 1 ≤ r) :
    ∀ M : Nat,
      2 * M ^ (2 * r + 1) + (2 * r + 1) * M ^ (2 * r) ≤ 2 * (2 * r + 1) * powSum r M := by sorry
