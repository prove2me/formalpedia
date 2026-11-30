-- Prove2me | solution 1 for Kyprianou.Ch05.jointPassageMomentZeroMarkFullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:47:13.805369+00:00
-- url     : https://prove2.me/submissions/8e8f05cc-305e-4b40-94dd-e71e72bdfebd

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The full zero-mark passage expectation equals one under almost sure finite passage. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (x : Real) (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    jointFirstPassageMoment P Y Yleft death 0 0 x false = 1 := by
  classical
  unfold jointFirstPassageMoment
  calc
    _ = ∫ _ : Omega, (1 : Real) ∂P := by
      apply integral_congr_ae
      filter_upwards [hfin] with w hw
      simp [hw]
    _ = 1 := by simp
