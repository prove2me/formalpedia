-- Prove2me | Theorems.hex_02.hex_92.Thm_rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1
-- name    : rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:17:17.668187+00:00
-- url     : https://prove2.me/theorems/029244ec-702e-58e9-a357-77c9dcde2430
-- title:
--   Reflecting an interval exchanges upward and downward exit laws
-- statement:
--   Reflect the process and send its starting point x to 1−x. The two strict entrance times and their respective two-sided exit overshoot laws are exchanged.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Set Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

theorem rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (x : ℝ) :
    let N := fun t w => -X t w
    (firstUpOfOne N (1-x) = firstDownOfZero X x) ∧
    (firstDownOfZero N (1-x) = firstUpOfOne X x) ∧
    (upperExitOvershootLaw P N (1-x) = lowerExitOvershootLaw P X x) ∧
    (lowerExitOvershootLaw P N (1-x) = upperExitOvershootLaw P X x) := by sorry
