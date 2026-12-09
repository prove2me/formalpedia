-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.finitePassageRewardSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:05.056145+00:00
-- url     : https://prove2.me/submissions/1d839629-9026-4eb8-8f0b-699216541204

import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- At a finite stopping time, a nonnegative measurable past weight and an
arbitrary measurable shifted-path payoff have product expectation. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0)))
    (d : Ω → ℝ≥0∞) (hd : Measurable[hS.measurableSpace] d)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, d ω * G (fun u => L.X (s ω + u) ω - L.X (s ω) ω) ∂P) =
      (∫⁻ ω, d ω ∂P) * (∫⁻ ω, G (fun u => L.X u ω) ∂P) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let X (ω : Ω) : ℝ≥0 → ℝ := fun u => L.X u ω
  let Y (ω : Ω) : ℝ≥0 → ℝ := fun u => L.X (s ω + u) ω - L.X (s ω) ω
  have hs : Measurable s := by
    have H : Measurable (fun ω => (s ω : ℝ≥0∞)) := hS.measurable.mono hS.measurableSpace_le le_rfl
    simpa only [ENNReal.toNNReal_coe] using H.ennreal_toNNReal
  have hx : Measurable X := measurable_pi_lambda _ fun u => (L.adapted u).mono (𝓕.le _) le_rfl
  have hXm : Measurable (Function.uncurry L.X) := chat04_levy_joint_time_state_measurable L
  have hy : Measurable Y := measurable_pi_lambda _ fun u =>
    (hXm.comp ((hs.add_const u).prodMk measurable_id)).sub (hXm.comp (hs.prodMk measurable_id))
  have hd0 : Measurable d := hd.mono hS.measurableSpace_le le_rfl
  have hStop (r : ℝ≥0) : MeasurableSet[𝓕 r] {ω | s ω ≤ r} := by
    convert hS.measurableSet_le r using 1
    ext ω
    change s ω ≤ r ↔ (s ω : WithTop ℝ≥0) ≤ r
    exact WithTop.coe_le_coe.symm
  have hProd : (P.map (fun ω => (d ω,Y ω))) = (P.map d).prod (P.map X) := by
    apply Measure.ext_prod
    intro A B hA hB
    let C := d ⁻¹' A
    have hC : MeasurableSet[hS.measurableSpace] C := hd hA
    let I := C.indicator (fun _ : Ω => (1 : ℝ))
    have hI : Measurable I := measurable_const.indicator (hS.measurableSpace_le _ hC)
    have hHistory (r : ℝ≥0) : MeasurableSet[𝓕 r] (C ∩ {ω | s ω ≤ r}) := by
      convert hC.2 r using 1
      ext ω
      simp only [mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe]
    have h := levy_strongMarkov_shiftedPath_indep_stoppedEvent L s hStop C hHistory
    have hSet : I ⁻¹' ({1} : Set ℝ) = C := by
      ext w
      by_cases hw : w ∈ C <;> simp [I,hw]
    have hr := congrArg (fun μ : Measure (ℝ × (ℝ≥0 → ℝ)) => μ ({1} ×ˢ B)) h
    rw [Measure.map_apply (hI.prodMk hy) ((measurableSet_singleton _).prod hB),
      Measure.prod_prod,Measure.map_apply hI (measurableSet_singleton _),
      Measure.map_apply hx hB,hSet] at hr
    rw [Measure.map_apply (hd0.prodMk hy) (hA.prod hB),
      Measure.prod_prod,Measure.map_apply hd0 hA,Measure.map_apply hx hB]
    have hpre : (fun w => (d w,Y w)) ⁻¹' (A ×ˢ B) =
        (fun w => (I w,Y w)) ⁻¹' (({1} : Set ℝ) ×ˢ B) := by
      ext w
      change (d w ∈ A ∧ Y w ∈ B) ↔ (I w ∈ ({1} : Set ℝ) ∧ Y w ∈ B)
      exact and_congr_left fun _ => by change w ∈ C ↔ w ∈ I ⁻¹' ({1} : Set ℝ); rw [hSet]
    rw [hpre]
    exact hr
  let H (z : ℝ≥0∞ × (ℝ≥0 → ℝ)) := z.1 * G z.2
  have hH : Measurable H := measurable_fst.mul (hG.comp measurable_snd)
  letI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hx.aemeasurable
  letI : IsProbabilityMeasure (P.map d) := Measure.isProbabilityMeasure_map hd0.aemeasurable
  calc
    _ = ∫⁻ z, H z ∂P.map (fun ω => (d ω,Y ω)) := (lintegral_map hH (hd0.prodMk hy)).symm
    _ = ∫⁻ z, H z ∂(P.map d).prod (P.map X) := by rw [hProd]
    _ = ∫⁻ w, ∫⁻ f, w * G f ∂P.map X ∂P.map d := lintegral_prod _ hH.aemeasurable
    _ = (∫⁻ w, w ∂P.map d) * (∫⁻ f, G f ∂P.map X) := by
      simp_rw [lintegral_const_mul _ hG]
      exact lintegral_mul_const _ measurable_id
    _ = _ := by
      rw [lintegral_map (f := fun w : ℝ≥0∞ => w) measurable_id hd0,lintegral_map hG hx]
