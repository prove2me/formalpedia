-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lowerStoppedCapFutureProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:29.989432+00:00
-- url     : https://prove2.me/submissions/9073a70e-b915-48aa-90fd-dfd07e9e0b84

import Theorems.hex_7b.hex_7b.Thm_Kyprianou_Ch08_StageB_avramProgressiveOfRightContinuousV1
import Theorems.hex_77.hex_f6.Thm_Kyprianou_Ch08_StageB_p2m810_finite_stopped_parameter_future_product
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ) (y : ℝ) (n : ℝ≥0) :
    let E := {w | τ w ≤ (n : WithTop ℝ≥0)}
    let r : Ω → ℝ≥0 := fun w => (min (τ w) (n : WithTop ℝ≥0)).untopA
    let S : Ω → ℝ≥0 × ℝ := fun w => (r w, y+A.X (r w) w)
    let U : Ω → (ℝ≥0 → ℝ) := fun w t => A.X (r w+t) w-A.X (r w) w
    let V : Ω → (ℝ≥0 → ℝ) := fun w t => A.X t w
    MeasurableSet E ∧ Measurable S ∧ Measurable U ∧ Measurable V ∧
      (P.restrict E).map (fun w => (S w,U w)) =
        ((P.restrict E).map S).prod (P.map V) := by
  intro E r S U V
  let T : Ω → WithTop ℝ≥0 := fun w => min (τ w) (n : WithTop ℝ≥0)
  have hT : MeasureTheory.IsStoppingTime F T := hτ.min_const n
  have hTr (w : Ω) : (r w : WithTop ℝ≥0) = T w := by
    change ((T w).untopA : WithTop ℝ≥0) = T w
    have hlt : T w < ⊤ := (min_le_right (τ w) (n : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top n)
    cases h : T w with
    | top => exact (ne_of_lt hlt h).elim
    | coe t => rfl
  have hTr' : (fun w => (r w : WithTop ℝ≥0)) = T := funext hTr
  have hStopR : MeasureTheory.IsStoppingTime F (fun w => (r w : WithTop ℝ≥0)) := by rw [hTr']; exact hT
  have hBaseE : MeasurableSet E := (F.le n) _ (hτ.measurableSet_le n)
  have hES (s : ℝ≥0) : MeasurableSet[F s] (E ∩ {w | r w ≤ s}) := by
    by_cases hns : n ≤ s
    · have he : E ∩ {w | r w ≤ s} = E := by
        apply inter_eq_left.mpr
        intro w _
        change r w ≤ s
        apply WithTop.coe_le_coe.mp
        rw [hTr]
        exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr hns)
      rw [he]
      exact (F.mono hns) _ (hτ.measurableSet_le n)
    · have hsn := lt_of_not_ge hns
      have he : E ∩ {w | r w ≤ s} = {w | τ w ≤ (s : WithTop ℝ≥0)} := by
        ext w
        change (τ w ≤ (n : WithTop ℝ≥0) ∧ r w ≤ s) ↔ τ w ≤ (s : WithTop ℝ≥0)
        have hrr : r w ≤ s ↔ T w ≤ (s : WithTop ℝ≥0) := by
          rw [← hTr w, WithTop.coe_le_coe]
        rw [hrr]
        change (τ w ≤ (n : WithTop ℝ≥0) ∧ min (τ w) n ≤ (s : WithTop ℝ≥0)) ↔ _
        rw [min_le_iff, or_iff_left (not_le_of_gt (WithTop.coe_lt_coe.mpr hsn))]
        exact ⟨And.right, fun h => ⟨h.trans (WithTop.coe_le_coe.mpr hsn.le),h⟩⟩
      rw [he]
      exact hτ.measurableSet_le s
  have hAProgress := avramProgressiveOfRightContinuousV1 A
  have hXStop := measurable_stoppedValue hAProgress hT
  have hIProgress : IsStronglyProgressive F (fun t (_ : Ω) => t) := by
    apply IsProgressive.isStronglyProgressive
    intro s
    exact measurable_subtype_coe.comp measurable_fst
  have hRStop := measurable_stoppedValue hIProgress hT
  have hR : Measurable[hT.measurableSpace] r := hRStop
  have hSStop : Measurable[hT.measurableSpace] S :=
    hR.prodMk (measurable_const.add hXStop)
  have hS : Measurable S := hSStop.mono hT.measurableSpace_le le_rfl
  have hSection (t : ℝ≥0) : Measurable (A.X t) := (A.adapted t).mono (F.le t) le_rfl
  have hXJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation A.X hSection A.rightCont
  have hr : Measurable r := hR.mono hT.measurableSpace_le le_rfl
  have hU : Measurable U := by
    apply measurable_pi_lambda
    intro t
    exact (hXJ.comp ((hr.add measurable_const).prodMk measurable_id)).sub
      (hXJ.comp (hr.prodMk measurable_id))
  have hV : Measurable V := measurable_pi_lambda _ hSection
  refine ⟨hBaseE,hS,hU,hV,?_⟩
  apply p2m810_finite_stopped_parameter_future_product A r hStopR E hES S hS
  intro C hC s
  have hh := (hSStop hC).2 s
  change MeasurableSet[F s] (S ⁻¹' C ∩ {w | T w ≤ (s : WithTop ℝ≥0)}) at hh
  simpa only [← hTr, WithTop.coe_le_coe] using hh
