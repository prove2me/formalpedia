-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.randomTimeEvaluationAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:47:09.265557+00:00
-- url     : https://prove2.me/submissions/8339968b-d8e5-458d-b638-195f998e6203

import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- The random-time evaluation theorem extends to almost surely measurable
random times, without requiring pointwise measurability of the time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (T : Omega → NNReal) (hT : AEMeasurable T P) :
    AEMeasurable (fun w => X (T w) w) P := by
  apply (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
    P X hX hRC (hT.mk T) hT.measurable_mk).congr
  filter_upwards [hT.ae_eq_mk] with w hw
  rw [hw]
