-- Prove2me | solution 1 for RefractedLevy2010.Bridges.downDensityCoefficientIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:44:50.290965+00:00
-- url     : https://prove2.me/submissions/ae67dbc9-289d-400f-a170-76b8d7fb23b4

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c5.hex_25.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailUniform
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ q r b : ℝ) (hδ : 0 < δ) (hq : 0 ≤ q) (hr : 0 < r) (hb : 0 ≤ b)
    (hrψ : X.ψ r-q = δ*r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hD0 : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    let c (y : ℝ) := if b ≤ y then Real.exp (-r*y)/δ else
      tailLaplace (fun z => deriv W (z-y)) r b
    IntegrableOn c (Ici 0) ∧ (∫ y in Ici (0 : ℝ),c y) = tailLaplace W r b := by
  intro c
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  let μ := volume.restrict (Ico 0 b)
  let ν := volume.restrict (Ioi b)
  let F (z : ℝ × ℝ) := Real.exp (-r*z.2)*deriv W (z.2-z.1)
  let f (y : ℝ) := tailLaplace (fun z => deriv W (z-y)) r b
  let g (y : ℝ) := Real.exp (-r*y)/δ
  letI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Ico_subset_Icc_self : Ico (0 : ℝ) b ⊆ Icc 0 b)).trans_lt measure_Icc_lt_top⟩
  have hFm : Measurable F := ((measurable_const.mul measurable_snd).exp).mul
    ((measurable_deriv W).comp (measurable_snd.sub measurable_fst))
  have hFn (z : ℝ × ℝ) : 0 ≤ F z := mul_nonneg (Real.exp_pos _).le hWmon.deriv_nonneg
  have hFT (y : ℝ) (hy : y ∈ Ico 0 b) :=
    Bridges.shiftedDerivativeTailUniform W r b y hr.le hy.1 hy.2.le hWmon hD0
  have hFi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ico (μ := volume)] with y hy
      exact (hFT y hy).1
    · refine (integrable_const (tailLaplace (deriv W) r 0)).mono'
        (hFm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico (μ := volume)] with y hy
      have he : (∫ z,‖F (y,z)‖ ∂ν) = ∫ z,F (y,z) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans (abs_of_nonneg (hFn _)))
      rw [he,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => hFn _)]
      exact (hFT y hy).2
  have hf : IntegrableOn f (Ico 0 b) := hFi.integral_prod_left
  have hS (z : ℝ) (hz : z ∈ Ioi b) :
      (∫ y,F (y,z) ∂μ) = Real.exp (-r*z)*(W z-W (z-b)) := by
    have hAC := Bridges.scaleAbsolutelyContinuous X hX q hq W hW (z-b) z
      (sub_nonneg.mpr hz.le) (sub_le_self _ hb)
    change (∫ y in Ico (0 : ℝ) b,Real.exp (-r*z)*deriv W (z-y)) = _
    rw [setIntegral_congr_set Ico_ae_eq_Icc,← setIntegral_congr_set Ioc_ae_eq_Icc,integral_const_mul,
      ← intervalIntegral.integral_of_le hb,intervalIntegral.integral_comp_sub_left,sub_zero,
      hAC.integral_deriv_eq_sub]
  have hSwap : (∫ y in Ico (0 : ℝ) b,f y) =
      ∫ z in Ioi b,Real.exp (-r*z)*(W z-W (z-b)) := by
    change (∫ y,(∫ z,F (y,z) ∂ν) ∂μ) = _
    rw [integral_integral_swap hFi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
    exact hS z hz
  have hqψ : q < X.ψ r := by linarith [mul_pos hδ hr]
  have hW0 : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hqψ).1
  have hW0eq : (∫ z in Ioi (0 : ℝ),Real.exp (-r*z)*W z) = (δ*r)⁻¹ := by
    simpa only [neg_mul,hrψ] using (hW.2.2.2.2 r hr.le hqψ).2
  obtain ⟨hWI,hWE⟩ := Bridges.translateTailLaplace W r (-b) b (by simpa only [neg_add_cancel] using hW0)
  have hWI' : IntegrableOn (fun z => Real.exp (-r*z)*W (z-b)) (Ioi b) := by
    simpa only [sub_eq_add_neg,add_comm] using hWI
  have hWE' : (∫ z in Ioi b,Real.exp (-r*z)*W (z-b)) = Real.exp (-r*b)*(δ*r)⁻¹ := by
    change tailLaplace (fun z => W (z-b)) r b = _
    have h0 : tailLaplace W r 0 = (δ*r)⁻¹ := hW0eq
    simpa only [sub_eq_add_neg,add_comm,add_neg_cancel,mul_neg,neg_mul,h0] using hWE
  have hfEq : (∫ y in Ico (0 : ℝ) b,f y) = tailLaplace W r b-Real.exp (-r*b)*(δ*r)⁻¹ := by
    rw [hSwap]
    simp_rw [mul_sub]
    rw [integral_sub (hW0.mono_set (Ioi_subset_Ioi hb)) hWI',hWE']
    rfl
  have hGI : IntegrableOn g (Ici b) := by
    have hh : IntegrableOn g (Ioi b) := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) b).div_const δ
    exact hh.congr_set_ae Ioi_ae_eq_Ici.symm
  have hGE : (∫ y in Ici b,g y) = Real.exp (-r*b)*(δ*r)⁻¹ := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    dsimp only [g]
    rw [integral_div,integral_exp_mul_Ioi (neg_neg_of_pos hr)]
    field_simp [hδ.ne',hr.ne']
  have hC1 : EqOn c f (Ico 0 b) := fun y hy => if_neg hy.2.not_ge
  have hC2 : EqOn c g (Ici b) := fun y hy => if_pos hy
  have hCu : Ico (0 : ℝ) b ∪ Ici b = Ici 0 := by
    ext y
    simp only [mem_union,mem_Ico,mem_Ici]
    constructor
    · rintro (H | H); exact H.1; exact hb.trans H
    · intro H
      by_cases hy : y < b
      · exact Or.inl ⟨H,hy⟩
      · exact Or.inr (le_of_not_gt hy)
  have hCd : Disjoint (Ico (0 : ℝ) b) (Ici b) := disjoint_left.mpr fun _ H J => H.2.not_ge J
  have hI1 : IntegrableOn c (Ico 0 b) := hf.congr_fun (fun y h => (hC1 h).symm) measurableSet_Ico
  have hI2 : IntegrableOn c (Ici b) := hGI.congr_fun (fun y h => (hC2 h).symm) measurableSet_Ici
  rw [← hCu]
  refine ⟨hI1.union hI2,?_⟩
  rw [setIntegral_union hCd measurableSet_Ici hI1 hI2,
    setIntegral_congr_fun measurableSet_Ico hC1,setIntegral_congr_fun measurableSet_Ici hC2,hfEq,hGE]
  ring
