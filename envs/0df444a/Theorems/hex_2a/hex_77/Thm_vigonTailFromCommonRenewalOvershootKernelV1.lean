-- Prove2me | Theorems.hex_2a.hex_77.Thm_vigonTailFromCommonRenewalOvershootKernelV1
-- name    : vigonTailFromCommonRenewalOvershootKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:47:44.343611+00:00
-- url     : https://prove2.me/theorems/2a77070d-347e-5ce4-adc5-d5520d6ec700
-- title:
--   Vigon jump-tail identity from common overshoot renewal integrals
-- statement:
--   Squeeze a renewal integral between values of its antitone tail at y and y+x. Cancel the positive finite renewal mass and let x decrease through 1/(n+1), using continuity from below and monotone convergence.

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem vigonTailFromCommonRenewalOvershootKernelV1
    (U Uhat Pi PiH : Measure ℝ)
    (hMass : ∀ x > (0 : ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤)
    (hCommon : ∀ x y : ℝ, 0 < x → 0 < y →
      (∫⁻ h in Icc 0 x, PiH (Ioi (y+x-h)) ∂U) =
        ∫⁻ h in Icc 0 x, ∫⁻ z in Ici 0, Pi (Ioi (y+x-h+z)) ∂Uhat ∂U) :
    ∀ y > (0 : ℝ), PiH (Ioi y) = ∫⁻ z in Ici 0, Pi (Ioi (y+z)) ∂Uhat  := by sorry
