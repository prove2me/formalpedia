-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_10_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:23:48.698144+00:00
-- url     : https://prove2.me/submissions/b26099d5-bf56-477f-afb1-6a9ff5e3ffb2

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_18.hex_74.Thm_Kyprianou_Ch08_StageB_source_result8_9_v3
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_e6.hex_ab.Thm_Kyprianou_Ch08_StageB_unrestrictedPotentialDensity_nonnegativeV1
import Theorems.hex_e4.hex_7f.Thm_Kyprianou_Ch08_StageB_tiltedScale_monotone_of_excursionRepresentationV1
import Theorems.hex_7a.hex_a3.Thm_Kyprianou_Ch08_StageB_deterministicLastExit_survivalKernelV1
import Theorems.hex_3a.hex_27.Thm_Kyprianou_Ch08_StageB_resolvent_weighted_lintegral_of_jointMeasurableV1
import Theorems.hex_69.hex_37.Thm_Kyprianou_Ch08_StageB_resolvent_density_weighted_realIntegralV1
import Theorems.hex_d9.hex_bd.Thm_Kyprianou_Ch08_StageB_lastExitShifted_threshold_jointMeasurableV1
import Theorems.hex_36.hex_4d.Thm_Kyprianou_Ch08_StageB_discountedMean_eq_lastThresholdLIntegralV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : exercise8_10_i := by
  intro Ω mΩ P hP D ψ W hψ hW _hDrift q y hq
  obtain ⟨F,A,hPath,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  obtain ⟨hΦ,U,hU,hDensity⟩ := source_result8_9_v3 Ω P D ψ W hψ hW q y hq
  obtain ⟨m,_,hRep,_,_⟩ := source_result8_2_v2 Ω P D ψ W hψ hW q hq.le
  let u : ℝ → ℝ := fun x => unrestrictedPotentialDensity ψ q (W q) (x-y)
  let g : ℝ → ℝ≥0∞ := fun x => P {w | NeverNegative A.X x w}
  let τ : Ω → WithTop ℝ≥0 := lastExitShifted A.X y
  have hWq := hW q hq.le
  have hNonneg (x : ℝ) : 0 ≤ u x := unrestrictedPotentialDensity_nonnegativeV1 ψ (W q) q hq
    hWq (sourceUpperPassageTransformV1 Ω P D ψ hψ).1 hΦ
    (tiltedScale_monotone_of_excursionRepresentationV1 ψ (W q) q m hWq hRep) (x-y)
  have hWm : Measurable (W q) := by
    let C := fun x : ℝ => W q (max x 0)
    have hC : Continuous C := by
      apply continuousOn_univ.mp
      exact hWq.2.2.2.1.comp ((continuous_id.max continuous_const).continuousOn)
        (fun x _ => le_max_right x 0)
    have heq : (Ici (0 : ℝ)).indicator C = W q := by
      funext x
      by_cases hx : x ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hx]
        dsimp only [C]
        rw [max_eq_left hx]
      · rw [indicator_of_notMem hx, hWq.2.1 x (lt_of_not_ge hx)]
    rw [← heq]
    exact hC.measurable.indicator measurableSet_Ici
  have hum : Measurable u := by
    have hm : Measurable (fun x : ℝ => x-y) := measurable_id.sub measurable_const
    exact (measurable_const.mul ((measurable_const.mul hm).exp)).sub (hWm.comp hm.neg)
  have hXm (t : ℝ≥0) : Measurable (A.X t) := (A.adapted t).mono (F.le t) le_rfl
  have hJoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation A.X hXm A.rightCont
  have hJointY : Measurable (fun p : ℝ≥0 × Ω => shifted A.X y p.1 p.2) := measurable_const.add hJoint
  have hU_A : IsResolvent P (shifted A.X y) q U := by
    refine ⟨hU.1, ?_⟩
    intro B hB
    rw [hU.2 B hB]
    apply lintegral_congr_ae
    apply Eventually.of_forall
    intro t
    change ENNReal.ofReal (Real.exp (-q*(t : ℝ))) * P {w | shifted D.X y t w ∈ B} =
      ENNReal.ofReal (Real.exp (-q*(t : ℝ))) * P {w | shifted A.X y t w ∈ B}
    congr 1
    apply measure_congr
    filter_upwards [hPath] with w hw
    change (y + D.X t w ∈ B) = (y + A.X t w ∈ B)
    rw [hw t]
  obtain ⟨hgm,hgzero,hMark⟩ := deterministicLastExit_survivalKernelV1 P F A y
  have hThresh := lastExitShifted_threshold_jointMeasurableV1 A.X y hJoint A.rightCont
  obtain ⟨_hInt, hLap⟩ := discountedMean_eq_lastThresholdLIntegralV1 P τ q hq hThresh
  change ENNReal.ofReal ((∫ w, discountedAt q (τ w) ∂P) / q) =
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
      P {w | lastExitShifted A.X y w ≤ (t : WithTop ℝ≥0)} ∂positiveTimeLebesgue at hLap
  simp_rw [hMark] at hLap
  have hLap' : ENNReal.ofReal ((∫ w, discountedAt q (τ w) ∂P) / q) = ∫⁻ x, g x ∂U :=
    hLap.trans (resolvent_weighted_lintegral_of_jointMeasurableV1 P (shifted A.X y) q U hJointY hU_A g hgm).symm
  have hn (w : Ω) : 0 ≤ discountedAt q (τ w) := by
    cases h : τ w <;> simp [discountedAt, Real.exp_nonneg]
  have hReal := congrArg ENNReal.toReal hLap'
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg hn) hq.le)] at hReal
  have hDr := resolvent_density_weighted_realIntegralV1 U u g hum hNonneg hgm
    (fun x => measure_ne_top P _) hgzero hDensity
  rw [hDr] at hReal
  have hGoal : (∫ w, discountedAt q (τ w) ∂P) =
      q * ∫ x in Ici (0 : ℝ), u x * (g x).toReal := by
    simpa [mul_comm] using (div_eq_iff hq.ne').mp hReal
  have hSame : (fun w => discountedAt q (lastExitShifted D.X y w)) =ᵐ[P]
      (fun w => discountedAt q (τ w)) := by
    filter_upwards [hPath] with w hw
    simp only [τ, lastExitShifted, lastNegativeVisit, shifted, hw]
  have hG (x : ℝ) : g x = P {w | NeverNegative D.X x w} := by
    apply measure_congr
    filter_upwards [hPath] with w hw
    change NeverNegative A.X x w = NeverNegative D.X x w
    unfold NeverNegative
    simp only [hw]
  rw [integral_congr_ae hSame, hGoal]
  simp only [u, hG]
