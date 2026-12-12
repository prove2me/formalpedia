-- Prove2me | Theorems.hex_41.hex_55.Thm_HarmonicFrameUncertainty_babel_welch_defect_all_k
-- name    : HarmonicFrameUncertainty.babel_welch_defect_all_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:03.791948+00:00
-- url     : https://prove2.me/theorems/41551e96-89f2-592d-b7e0-34cb356b3531
-- title:
--   Babel welch defect all k: **Theorem 16 (All-k Babel-Welch-Defect Lower Bound, Theorem 4.1(a)(ii)).**
-- statement:
--   **Theorem 16 (All-k Babel-Welch-Defect Lower Bound, Theorem 4.1(a)(ii)).**
--   Combining the frame-potential identity and top-k average dominance: if `mu * sumAll >= offSq`
--   (since every off-diagonal `|G_{ji}| <= mu`), `M * mu1k * (M - 1) >= k * sumAll`
--   (averaging Theorem 15 across rows), and `d * offSq = M * (M - d) + d * deltaTF`, then
--     `k * (M * (M - d) + d * deltaTF) <= d * M * (M - 1) * (mu * mu1k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.babel_welch_defect_all_k` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1094-L1121

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.babel_welch_defect_all_k (d M k offSq sumAll mu mu1k deltaTF : Int)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hmu : 0 ≤ mu)
    (hFP : d * offSq = M * (M - d) + d * deltaTF)
    (hL1L2 : offSq ≤ mu * sumAll)
    (hTopK : k * sumAll ≤ M * (M - 1) * mu1k) :
    k * (M * (M - d) + d * deltaTF) ≤ d * (M * (M - 1) * (mu * mu1k)) := by sorry
