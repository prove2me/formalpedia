-- Prove2me | Theorems.hex_1d.hex_9e.Thm_HarmonicFrameUncertainty_finSumNat_le_of_pointwise
-- name    : HarmonicFrameUncertainty.finSumNat_le_of_pointwise
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:15.79469+00:00
-- url     : https://prove2.me/theorems/1d9e25dc-0857-5b10-bb6c-64b88f0d0604
-- title:
--   Fin Sum Nat le of pointwise (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.finSumNat_le_of_pointwise` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1143-L1152

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.finSumNat_le_of_pointwise :
    ∀ (n : Nat) (f g : Fin n -> Nat),
      (∀ i, f i ≤ g i) → finSumNat n f ≤ finSumNat n g := by sorry
