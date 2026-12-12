-- Prove2me | Theorems.hex_00.hex_3d.Thm_HarmonicFrameUncertainty_finSumNat_mul_right
-- name    : HarmonicFrameUncertainty.finSumNat_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:21.174455+00:00
-- url     : https://prove2.me/theorems/003da22a-63ba-5232-b367-b59704dbf26c
-- title:
--   Fin Sum Nat mul right (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.finSumNat_mul_right` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1154-L1159

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.finSumNat_mul_right (c : Nat) :
    ∀ (n : Nat) (f : Fin n -> Nat),
      finSumNat n (fun i => f i * c) = finSumNat n f * c := by sorry
