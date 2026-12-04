-- Prove2me | Theorems.hex_30.hex_06.Thm_rogozinStableClockMaximumScalingViaRawKernelV1
-- name    : rogozinStableClockMaximumScalingViaRawKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:09:33.192376+00:00
-- url     : https://prove2.me/theorems/300685e2-3ef3-5ab7-a24c-e4bfe67eb476
-- title:
--   Stable running maximum scaling at an independent clock
-- statement:
--   For a strictly stable real Lévy process with the stated one-time scaling, scale an independent nonnegative observation clock by a positive factor a. The running maximum observed at the scaled clock has the same law as the original running maximum multiplied by a^(1/alpha). The clock may have any law.
-- source:
--   Stable Lévy scaling at a shared independent clock, for the ladder-height power in Kyprianou Chapter 7 and Rogozin.

import Mathlib
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinStableClockMaximumScalingViaRawKernelV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ) (alpha : ℝ)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha)) * X 1 w ∈ B})
    (e : Ω → NNReal) (he : Measurable e) (hInd : IndepFun e (fun w t => X t w) P)
    (a : NNReal) (ha : 0 < a) :
    P.map (fun w => runningMaximum X (a*e w) w) =
      P.map (fun w => ((a:ℝ)^(1/alpha)) * runningMaximum X (e w) w) := by sorry
