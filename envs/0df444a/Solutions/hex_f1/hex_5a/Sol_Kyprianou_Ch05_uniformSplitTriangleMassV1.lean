-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitTriangleMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:08.860451+00:00
-- url     : https://prove2.me/submissions/1549af21-b6bc-4e50-bc3c-b4ea75194242

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Triangle mass equals the first moment. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤) :
    (Pi.prod volume) {p : Real × Real | 0 ≤ p.2 ∧ p.2 < p.1} < ⊤ := by
  classical
  let S : Set (Real × Real) := {p | 0 ≤ p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  change (Pi.prod volume) S < ⊤
  rw [Measure.prod_apply hS]
  have he (v : Real) : Prod.mk v ⁻¹' S = Ico 0 v := rfl
  simp only [he, Real.volume_Ico, sub_zero]
  convert hMoment using 1
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro v
  by_cases hv : 0 < v
  · simp [hv]
  · simp [hv, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hv)]
