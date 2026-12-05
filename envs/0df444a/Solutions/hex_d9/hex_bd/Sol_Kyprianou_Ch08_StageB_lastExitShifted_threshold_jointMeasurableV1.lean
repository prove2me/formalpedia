-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lastExitShifted_threshold_jointMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:05.027237+00:00
-- url     : https://prove2.me/submissions/50acc48d-1ae7-4c3f-921e-1883a8ab6836

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (y : ℝ)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    MeasurableSet {p : ℝ≥0 × Ω | lastExitShifted X y p.2 ≤ (p.1 : WithTop ℝ≥0)} := by
  obtain ⟨S,hSC,hSD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ : Countable S := hSC.to_subtype
  let I := {u : S // 0 < u.1}
  rw [show {p : ℝ≥0 × Ω | lastExitShifted X y p.2 ≤ (p.1 : WithTop ℝ≥0)} =
      ⋂ j : I, {p : ℝ≥0 × Ω | 0 ≤ y + X (p.1+j.1.1) p.2} by
    ext p
    rw [mem_ofPred_eq, lastExitShifted_le_iff_futureNonnegativeV1, mem_iInter]
    have hShift (u : ℝ≥0) : ContinuousWithinAt (fun v => X (p.1+v) p.2) (Ici u) u :=
      (hRight p.2 (p.1+u)).comp (continuous_const.add continuous_id).continuousWithinAt
        (fun v hv => add_le_add_right (show u ≤ v from hv) p.1)
    exact neverNegative_iff_densePositiveV1 (fun u (w : Ω) => X (p.1+u) w) y p.2 S hSD hShift]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_le measurable_const
    (measurable_const.add (hJoint.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)))
