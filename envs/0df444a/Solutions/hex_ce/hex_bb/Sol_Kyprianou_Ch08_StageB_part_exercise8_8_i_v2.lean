-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_8_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:41:19.724033+00:00
-- url     : https://prove2.me/submissions/e288ef13-5ae0-4490-a069-e98b2c6a050c

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
import Theorems.hex_2d.hex_1b.Thm_Kyprianou_Ch08_StageB_completed_real_levy_sections
import Theorems.hex_36.hex_e3.Thm_Kyprianou_Ch08_StageB_completed_standard_brownian_continuous_version
import Theorems.hex_58.hex_9c.Thm_Kyprianou_Ch08_StageB_standard_brownian_regular_strict_up
import Theorems.hex_b8.hex_10.Thm_Kyprianou_Ch08_StageB_diagonal_contact_iff_strict_clock_fixed_ae
import Theorems.hex_5f.hex_b6.Thm_Kyprianou_Ch08_StageB_strict_upper_fixed_iff_positive_clock_difference_hit
import Theorems.hex_0e.hex_b9.Thm_Kyprianou_Ch08_StageB_nonnegative_levy_laplace_determines_path_law
import Theorems.hex_6e.hex_26.Thm_Kyprianou_Ch08_StageB_positive_time_clock_difference_hit_law
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_e8.hex_63.Thm_completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_c0.hex_0d.Thm_Kyprianou_Ch01_brownianPassageHalfStableLevyProcessZeroBoundaryV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch03 Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution : exercise8_8_i := by
  intro Ω mΩ P hP B S hB hS
  let C := NullMeasurableSpace Ω P
  let R : Measure C := P.completion
  let B' : ℝ≥0 → C → ℝ := fun t w => B t w
  let S' : ℝ≥0 → C → ℝ := fun t w => S t w
  haveI hR : IsProbabilityMeasure R := ⟨(Measure.completion_apply P univ).trans measure_univ⟩
  haveI hRC : R.IsComplete := inferInstance
  obtain ⟨hB'm, hB'L, hB'e⟩ := completed_real_levy_sections P B hB.1
  obtain ⟨hS'm, hS'L, hS'e⟩ := completed_real_levy_sections P S hS.1
  have hB' : IsStandardBrownian R B' := by
    refine ⟨hB'L, hB.2.1, fun t θ => ?_⟩
    change charFun (P.completion.map (B' t)) θ = _
    rw [hB'e t]
    exact hB.2.2 t θ
  obtain ⟨Y, hYB, hYM, hYC, hYStd, hYLin⟩ :=
    completed_standard_brownian_continuous_version R B' hB' hB'm
  obtain ⟨F, hNF⟩ := completedNaturalFiltrationExistsV1 R Y hYM
  have he0 : (fun (t : ℝ≥0) w => if t = 0 then 0 else Y t w) = Y := by
    funext t w
    by_cases ht : t = 0
    · subst t
      simp [hYStd.1.start_zero]
    · simp [ht]
  have hn0 : IsCompletedNaturalFiltration R (fun t w => if t = 0 then 0 else Y t w) F := by
    rw [he0]
    exact hNF
  have hAd := (completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1 R Y
    (Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource R Y hYStd.1 hYM) F hn0).2
  have hReg := standard_brownian_regular_strict_up R Y hYStd hYM
  have hContact := diagonal_contact_iff_strict_clock_fixed_ae R F Y hYStd.1 hNF hAd hYM hYC hReg
  let T : ℝ≥0 → C → ℝ := fun s w =>
    if s = 0 then 0 else match firstUpperPassage Y (s : ℝ) w with
      | none => 0
      | some r => (r : ℝ)
  obtain ⟨_, hT, hTL⟩ := brownianPassageHalfStableLevyProcessZeroBoundaryV2 R Y hYLin hYM hYC
  have hTm (t : ℝ≥0) : Measurable (T t) := by
    apply (aemeasurable_iff_measurable (μ := R)).mp
    have hh := (hT.stationary_increments 0 t).aemeasurable_snd
    change AEMeasurable (fun w => T t w - T 0 w) R at hh
    have hT0 : T 0 = (fun _ => 0) := hT.start_zero
    simpa only [hT0, sub_zero] using hh
  have hTpos (t : ℝ≥0) : 0 ≤ᵐ[R] T t := ae_of_all R fun w => by
    classical
    unfold T
    split <;> rename_i h
    · exact le_rfl
    · cases firstUpperPassage Y (t : ℝ) w using WithTop.recTopCoe <;> positivity
  have hSpos (t : ℝ≥0) : 0 ≤ᵐ[R] S' t :=
    hS.2.1.mono fun w hw => (hw.1.symm.trans_le (hw.2 (bot_le)))
  have hSL (t : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) :
      (∫ w, Real.exp (-β * S' t w) ∂ R) = Real.exp (-(t : ℝ) * Real.sqrt (2 * β)) := by
    have hm : Measurable (fun x : ℝ => Real.exp (-β * x)) := by fun_prop
    have hSm : AEMeasurable (S t) P := by
      have hh := (hS.1.stationary_increments 0 t).aemeasurable_snd
      change AEMeasurable (fun w => S t w - S 0 w) P at hh
      simpa only [hS.1.start_zero, sub_zero] using hh
    calc
      _ = ∫ x, Real.exp (-β * x) ∂ (R.map (S' t)) :=
        (integral_map (hS'm t).aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ w, Real.exp (-β * S t w) ∂P := by
        change ∫ x, Real.exp (-β * x) ∂(P.completion.map (S' t)) = _
        rw [hS'e t]
        exact integral_map hSm hm.aestronglyMeasurable
      _ = _ := hS.2.2 t β hβ
  have hLaw := nonnegative_levy_laplace_determines_path_law R R T S' hT hS'L
    hTm hS'm hTpos hSpos (fun t β hβ => by
      rw [hSL t β hβ.le]
      by_cases ht : t = 0
      · subst t
        simp [T]
      · exact (hTL t β (pos_iff_ne_zero.mpr ht) hβ.le).2)
  have h0 : R {w | BrownianDiagonalContact B' w} = R {w | BrownianDiagonalContact Y w} := by
    apply measure_congr
    filter_upwards [hYB] with w hw
    change BrownianDiagonalContact B' w = BrownianDiagonalContact Y w
    apply propext
    simp only [BrownianDiagonalContact, runningSup, hw]
  have h1 : R {w | BrownianDiagonalContact Y w} =
      R {w | hitNegative (fun t w => (t : ℝ) - T t w) 0 w ≠ ⊤} := by
    apply measure_congr
    filter_upwards [hContact] with w hw
    exact propext (hw.trans (strict_upper_fixed_iff_positive_clock_difference_hit Y w))
  have h2 := positive_time_clock_difference_hit_law R T S' hT hS'L hTm hS'm hLaw
  exact congrArg ENNReal.toReal (h0.trans (h1.trans h2))
