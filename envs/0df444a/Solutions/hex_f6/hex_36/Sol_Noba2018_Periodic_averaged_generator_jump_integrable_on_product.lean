-- Prove2me | solution 1 for Noba2018.Periodic.averaged_generator_jump_integrable_on_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:15:32.734511+00:00
-- url     : https://prove2.me/submissions/5292296d-3572-4182-91d1-e00f23ad21d7

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
private theorem levy_quadratic_weight_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    Integrable (fun z : ℝ => min 1 (z^2)) L.ν := by
  refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 L.ν_integrable⟩
  intro z
  positivity

private theorem levy_bv_linear_weight_integrable_on_negative
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hBV : L.BoundedVariation) :
    IntegrableOn (fun z : ℝ => min 1 |z|) (Iio (0 : ℝ)) L.ν := by
  have H : IntegrableOn (fun z : ℝ => |z|) (Ioo (-1 : ℝ) 0) L.ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 hBV.2⟩
    exact fun z => abs_nonneg z
  have HI := (H.integrable_indicator measurableSet_Ioo).add (levy_quadratic_weight_integrable L)
  apply HI.integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))] with z hz
  change ‖min 1 |z|‖ ≤ (Ioo (-1 : ℝ) 0).indicator (fun z => |z|) z + min 1 (z^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : -1 < z
  · rw [indicator_of_mem (show z ∈ Ioo (-1 : ℝ) 0 from ⟨h,hz⟩)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  · have h' : (1 : ℝ) ≤ |z| := by rw [abs_of_neg hz]; linarith
    have hh : (1 : ℝ) ≤ z^2 := by nlinarith
    rw [min_eq_left h',min_eq_left hh,indicator_of_notMem (fun hz' => h hz'.1),zero_add]

/-- An integrable bound depending only on the jump mark dominates a
jointly measurable residual on the product with any finite shift law. -/
private theorem integrable_product_of_mark_envelope
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [SFinite ν]
    (J : ℝ × ℝ → ℝ) (hJ : AEStronglyMeasurable J (μ.prod ν))
    (K : ℝ → ℝ) (hK : Integrable K ν)
    (h : ∀ᵐ p ∂(μ.prod ν), ‖J p‖ ≤ K p.2) : Integrable J (μ.prod ν) := by
  have hK' : Integrable (fun p : ℝ × ℝ => K p.2) (μ.prod ν) := by
    refine (integrable_prod_iff ?_).2 ?_
    · exact hK.aestronglyMeasurable.comp_snd
    · refine ⟨ae_of_all _ (fun _ => hK),?_⟩
      change Integrable (fun _ : ℝ => ∫ y, ‖K y‖ ∂ν) μ
      exact integrable_const _
  exact hK'.mono' hJ h

/-- Uniform compact shift domination yields integrability of the actual
jump residual on the entire product. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hab : a ≤ b) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f) :
    Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2)
      (μ.prod (L.ν.restrict (Iio (0 : ℝ)))) := by
  let ν := L.ν.restrict (Iio (0 : ℝ))
  haveI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  let J := fun p : ℝ × ℝ => SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2
  have hm : Measurable J := by
    have H : Measurable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
      (show Measurable (1 : ℝ → ℝ) from measurable_const).indicator measurableSet_Ioo
    have ζ : Measurable (fun p : ℝ × ℝ => x+p.1) := measurable_const.add measurable_fst
    exact ((hf.comp (ζ.add measurable_snd)).sub (hf.comp ζ)).sub
      ((((measurable_deriv f).comp ζ).mul measurable_snd).mul (H.comp measurable_snd))
  have hs : ∀ᵐ p ∂(μ.prod ν), x+p.1 ∈ Icc (x+a) (x+b) := by
    have H := hμ.mono (fun s hs => show x+s ∈ Icc (x+a) (x+b) from
      ⟨add_le_add_right hs.1 x,add_le_add_right hs.2 x⟩)
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst.ae H
  have hz : ∀ᵐ p ∂(μ.prod ν), p.2 < 0 := by
    have H : ∀ᵐ z ∂ν, z < 0 := ae_restrict_mem measurableSet_Iio
    exact MeasureTheory.Measure.quasiMeasurePreserving_snd.ae H
  have hl : x+a ≤ x+b := add_le_add_right hab x
  by_cases hbv : L.BoundedVariation
  · obtain ⟨C,hC,hB⟩ := generator_integrand_negative_compact_envelope f hZero hCont
      (x+a) (x+b) hx hl (hSmooth.1 hbv) 1 (Or.inl rfl) (by omega)
    apply integrable_product_of_mark_envelope J hm.aestronglyMeasurable _
      ((levy_bv_linear_weight_integrable_on_negative L hbv).const_mul C)
    filter_upwards [hs,hz] with p hp hz using by simpa using hB _ hp _ hz
  · have H := hSmooth.2 hbv
    obtain ⟨C,hC,hB⟩ := generator_integrand_negative_compact_envelope f hZero hCont
      (x+a) (x+b) hx hl (H.of_le (by norm_num)) 2 (Or.inr rfl) (fun _ => H)
    apply integrable_product_of_mark_envelope J hm.aestronglyMeasurable _
      ((levy_quadratic_weight_integrable L).integrableOn.const_mul C)
    filter_upwards [hs,hz] with p hp hz using by simpa [sq_abs] using hB _ hp _ hz
