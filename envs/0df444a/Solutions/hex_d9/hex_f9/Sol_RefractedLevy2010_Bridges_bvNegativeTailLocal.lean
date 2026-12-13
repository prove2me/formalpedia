-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvNegativeTailLocal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:12:07.91548+00:00
-- url     : https://prove2.me/submissions/4dc8896b-0a34-45f2-be57-cb1b373715f8

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    (∀ s : ℝ, 0 < s → X.ν (Iio (-s)) < ∞) ∧
    ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun s : ℝ => (X.ν (Iio (-s))).toReal) (Ioc 0 R) := by
  let ν := X.ν.restrict (Iio (0 : ℝ))
  have hν : IsLevyMeasure X.ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)) X.ν_Ici,
      X.ν_integrable⟩
  letI : SigmaFinite X.ν := hν.sigmaFinite
  letI : SFinite ν := by dsimp [ν]; infer_instance
  have hi := chat07_bv_negative_jump_min_abs_integrable X hBV
  have hl : (∫⁻ y, ENNReal.ofReal (min 1 |y|) ∂ν) < ∞ := by
    apply lt_of_le_of_lt _ hi.2
    simp only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] at *
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hres (s : ℝ) (hs : 0 < s) : ν (Iio (-s)) = X.ν (Iio (-s)) := by
    rw [Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr
      (Iio_subset_Iio (by linarith : -s ≤ 0))]
  have hfin (s : ℝ) (hs : 0 < s) : X.ν (Iio (-s)) < ∞ := by
    let c := ENNReal.ofReal (min 1 s)
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hs)).ne'
    rw [← hres s hs]
    have hL : c * ν (Iio (-s)) ≤ ∫⁻ y, ENNReal.ofReal (min 1 |y|) ∂ν := by
      rw [← setLIntegral_const,← lintegral_indicator measurableSet_Iio]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Iio (-s)
      · rw [indicator_of_mem hy]
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by linarith [neg_le_abs y, mem_Iio.mp hy]))
      · rw [indicator_of_notMem hy]
        exact bot_le
    by_contra! H
    have ht : ν (Iio (-s)) = ⊤ := top_le_iff.mp H
    simpa [ht,ENNReal.mul_top hc] using hL.trans_lt hl
  refine ⟨hfin,?_⟩
  intro R hR
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  let F : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 < -p.1}.indicator 1
  have hF : Measurable F :=
    measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
  have hK (s : ℝ) : (∫⁻ y, F (s,y) ∂ν) = ν (Iio (-s)) := by
    change (∫⁻ y, (Iio (-s)).indicator 1 y ∂ν) = _
    rw [lintegral_indicator measurableSet_Iio]
    simp [Measure.restrict_apply]
  have hM : Measurable (fun s : ℝ => (ν (Iio (-s))).toReal) := by
    simp_rw [← hK]
    exact hF.lintegral_prod_right'.ennreal_toReal
  have hTon : (∫⁻ s, ν (Iio (-s)) ∂μ) < ∞ := by
    simp_rw [← hK]
    have hSwap := lintegral_lintegral_swap (μ := μ) (ν := ν)
      (f := fun s y => F (s,y)) (show AEMeasurable _ (μ.prod ν) from hF.aemeasurable)
    rw [hSwap]
    have hB (y : ℝ) : (∫⁻ s, F (s,y) ∂μ) ≤
        ENNReal.ofReal (max R 1) * ENNReal.ofReal (min 1 |y|) := by
      have hf : (fun s : ℝ => F (s,y)) = (Iio (-y)).indicator 1 := by
        funext s
        have H : y < -s ↔ s < -y := by constructor <;> intro hh <;> linarith
        have HH : (s,y) ∈ {p : ℝ × ℝ | p.2 < -p.1} ↔ s ∈ Iio (-y) := H
        by_cases hs : s ∈ Iio (-y)
        · exact (indicator_of_mem (HH.mpr hs) (1 : ℝ × ℝ → ℝ≥0∞)).trans (indicator_of_mem hs (1 : ℝ → ℝ≥0∞)).symm
        · exact (indicator_of_notMem (fun h => hs (HH.mp h)) (1 : ℝ × ℝ → ℝ≥0∞)).trans (indicator_of_notMem hs (1 : ℝ → ℝ≥0∞)).symm
      rw [hf,lintegral_indicator measurableSet_Iio]
      change (∫⁻ s in Iio (-y), (1 : ℝ≥0∞) ∂μ) ≤ _
      rw [setLIntegral_const,one_mul,Measure.restrict_apply measurableSet_Iio]
      rw [← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right R 1))]
      have hA : (Iio (-y) ∩ Ioc 0 R) ⊆ Ioc 0 (min R |y|) := by
        intro s hs
        exact ⟨hs.2.1,le_min hs.2.2 (by linarith [neg_le_abs y,mem_Iio.mp hs.1])⟩
      refine (measure_mono hA).trans ?_
      rw [Real.volume_Ioc,sub_zero]
      apply ENNReal.ofReal_le_ofReal
      by_cases hy : |y| ≤ 1
      · rw [min_eq_right hy]
        have H : |y| ≤ max R 1 * |y| :=
          le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _)
        exact (min_le_right _ _).trans H
      · rw [min_eq_left (le_of_not_ge hy),mul_one]
        exact (min_le_left _ _).trans (le_max_left _ _)
    refine (lintegral_mono hB).trans_lt ?_
    have hMeas : Measurable (fun a : ℝ => ENNReal.ofReal (min 1 |a|)) :=
      (measurable_const.min measurable_id.abs).ennreal_ofReal
    rw [lintegral_const_mul _ hMeas]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hl
  have hfun : (fun s : ℝ => (X.ν (Iio (-s))).toReal) =ᵐ[μ]
      (fun s : ℝ => (ν (Iio (-s))).toReal) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => congrArg ENNReal.toReal (hres s hs.1).symm)
  refine Integrable.congr ⟨hM.aestronglyMeasurable,?_⟩ hfun.symm
  exact (lintegral_mono fun s => by
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le).trans_lt hTon
