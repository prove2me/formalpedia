-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_universe_nonnegative_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:56:46.431557+00:00
-- url     : https://prove2.me/submissions/f7cbd948-9ec8-430a-9da7-a615df9f5543

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Filtration
import Theorems.hex_e0.hex_83.Thm_AvramDividend_Classical_avram_twoagentA_original_allnu_full_horizon_physical_marked_compensator_equality
import Theorems.hex_a3.hex_48.Thm_AvramDividend_Classical_avram_a99_original_measurable_physical_marked_jump_measure_dirac_enumeration_20261114
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The intrinsic right-continuous-filtration compensator at a finite horizon,
    expressed directly as a nonnegative kernel identity on actual jumps. -/
theorem solution {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : AvramDividend.Classical.SpectrallyNegativeLevy P F) (T : ℝ≥0) :
    let sP : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) :=
      F.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun w =>
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t w -
        Function.leftLim (fun u : ℝ≥0 => X.X u w) t ≠ 0}).map
        (fun t => (t, X.X t w - Function.leftLim (fun u : ℝ≥0 => X.X u w) t)))
    ∃ μ : @Measure (ℝ≥0 × Ω) F.rightCont.predictable,
      μ univ < ⊤ ∧
      (∀ E : Set (ℝ≥0 × Ω), MeasurableSet[F.rightCont.predictable] E →
        μ E = ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) E) ∧
      ∀ (g : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞), Measurable[sP] g →
        (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ), g ((p.1,w),p.2) ∂(NX w) ∂P) =
          @lintegral ((ℝ≥0 × Ω) × ℝ) sP
            (letI : MeasurableSpace (ℝ≥0 × Ω) := F.rightCont.predictable
             μ.prod (X.ν.restrict (Iio 0))) g := by
  classical
  intro sP NX
  have hpred : F.rightCont.predictable ≤
      (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
    apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact (measurableSet_singleton _).prod (F.rightCont.le' _ _ hA)
    · intro i A hA
      exact measurableSet_Ioi.prod (F.rightCont.le' _ _ hA)
  have hpredmap : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) inferInstance
      F.rightCont.predictable id := measurable_id'' hpred
  let J : Ω → (ℝ≥0 × ℝ) → ((ℝ≥0 × Ω) × ℝ) := fun w p => ((p.1,w),p.2)
  have hJ (w : Ω) : @Measurable (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ)
      inferInstance sP (J w) :=
    (hpredmap.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  let K : Ω → @Measure ((ℝ≥0 × Ω) × ℝ) sP :=
    fun w => @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ)
      inferInstance sP (J w) (NX w)
  obtain ⟨C, A, Y, hC, hA, hY, hNX⟩ :=
    AvramDividend.Classical.avram_a99_original_measurable_physical_marked_jump_measure_dirac_enumeration_20261114 X
  have hMapK (w : Ω) :
      K w = Measure.sum (fun n => (A n).indicator
        (fun _ => @Measure.dirac ((ℝ≥0 × Ω) × ℝ) sP ((C n w,w),Y n w)) w) := by
    change _ = _
    have hNXw : NX w = Measure.sum (fun n => (A n).indicator
        (fun _ => Measure.dirac (C n w,Y n w)) w) := hNX w
    change @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ)
      inferInstance sP (J w) (NX w) = _
    rw [hNXw, Measure.map_sum (hJ w).aemeasurable]
    congr 1
    funext n
    by_cases hw : w ∈ A n
    · simp only [indicator_of_mem hw]
      exact Measure.map_dirac' (hJ w) _
    · simp [indicator_of_notMem hw]
  have hK : @Measurable Ω (@Measure ((ℝ≥0 × Ω) × ℝ) sP) m inferInstance K := by
    apply Measure.measurable_of_measurable_coe K
    intro B hB
    simp_rw [hMapK, Measure.sum_apply _ hB]
    apply Measurable.ennreal_tsum
    intro n
    have hn : @Measurable Ω ((ℝ≥0 × Ω) × ℝ) m sP
        (fun w => ((C n w,w),Y n w)) :=
      (hpredmap.comp ((hC n).prodMk measurable_id)).prodMk (hY n)
    apply (Measure.measurable_coe hB).comp
    exact (Measure.measurable_dirac.comp hn).indicator (hA n)
  obtain ⟨μ, hμfin, hμ, hcomp⟩ :=
    AvramDividend.Classical.avram_twoagentA_original_allnu_full_horizon_physical_marked_compensator_equality X T
  refine ⟨μ, hμfin, hμ, ?_⟩
  intro g hg
  let B : Set ((ℝ≥0 × Ω) × ℝ) := {p | p.1.1 ≤ T}
  have hB : MeasurableSet[sP] B := by
    have hh : MeasurableSet[F.rightCont.predictable] ((Iic T : Set ℝ≥0) ×ˢ (univ : Set Ω)) := by
      have hs := measurableSet_predictable_Ioi_prod
        (𝓕 := F.rightCont) (i := T) (s := (univ : Set Ω)) MeasurableSet.univ
      convert hs.compl using 1
      ext p
      simp
    have hhfst : @Measurable ((ℝ≥0 × Ω) × ℝ) (ℝ≥0 × Ω)
        sP F.rightCont.predictable Prod.fst := measurable_fst
    have hBeq : B = Prod.fst ⁻¹' (Iic T ×ˢ (univ : Set Ω)) := by
      ext p
      change (p.1.1 ≤ T) ↔ p.1 ∈ Iic T ×ˢ (univ : Set Ω)
      simp
    rw [hBeq]
    exact hh.preimage hhfst
  let gB := B.indicator g
  have hgB : Measurable[sP] gB := hg.indicator hB
  have hcomp' : (@Measure.bind Ω ((ℝ≥0 × Ω) × ℝ) m sP P K).restrict B =
      (letI : MeasurableSpace (ℝ≥0 × Ω) := F.rightCont.predictable
       μ.prod (X.ν.restrict (Iio 0))) := hcomp
  rw [← hcomp', ← lintegral_indicator hB]
  change _ = ∫⁻ p, gB p ∂(@Measure.bind Ω ((ℝ≥0 × Ω) × ℝ) m sP P K)
  rw [Measure.lintegral_bind hK.aemeasurable hgB.aemeasurable]
  apply lintegral_congr
  intro w
  change _ = ∫⁻ p, gB p ∂(@Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ)
    inferInstance sP (J w) (NX w))
  rw [lintegral_map hgB (hJ w), ← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  apply lintegral_congr
  intro p
  simp [gB, B, J, Set.indicator_apply]
