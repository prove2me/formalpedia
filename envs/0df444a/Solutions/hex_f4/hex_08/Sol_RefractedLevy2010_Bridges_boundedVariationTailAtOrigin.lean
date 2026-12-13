-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedVariationTailAtOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:06:07.033881+00:00
-- url     : https://prove2.me/submissions/6b4bdf79-fe6e-4417-8a84-561624bc46df

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Theorems.hex_9e.hex_69.Thm_RefractedLevy2010_Bridges_negativeTailWeightedTonelli

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (r : ℝ) (hr : 0<r) :
    let A (y : ℝ) := (X.ν (Iio (-y))).toReal
    IntegrableOn (fun y=>Real.exp (-r*y)*A y) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ),Real.exp (-r*y)*A y) = X.drift-X.ψ r/r := by
  intro A
  let ν := X.ν
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  have hNeg : ∀ᵐ z ∂ν,z<0 := by
    rw [ae_iff,show {z : ℝ | ¬ z<0} = Ici 0 from by ext z; simp]
    exact X.ν_Ici
  have hνr : ν.restrict (Iio 0)=ν := Measure.restrict_eq_self_of_ae_mem hNeg
  have hB (y : ℝ) (hy : 0<y) : ν (Iio (-y))<⊤ := by
    refine (measure_mono (show Iio (-y) ⊆ {z : ℝ | y≤|z|} from fun z hz => ?_)).trans_lt
      (hν.measure_setOf_abs_ge_lt_top hy)
    have h : z< -y := hz
    rw [mem_setOf_eq,abs_of_neg (h.trans (neg_neg_of_pos hy))]
    linarith
  let B (z : ℝ) := Real.exp (r*z)-1-r*z*(Ioo (-1:ℝ) 1).indicator (fun _=>(1:ℝ)) z
  let J (z : ℝ) := (Ioo (-1:ℝ) 0).indicator (fun z=>z) z
  have hb : Integrable B ν := by rw [← hνr]; exact levy_compensated_jump_integrable_nonneg X r hr.le
  have hi := chat07_bv_negative_jump_min_abs_integrable X hBV
  have hJ : Integrable J ν := by
    rw [← hνr]
    apply hi.mono' (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iio (μ := ν)] with z hz
    change ‖J z‖ ≤ min 1 |z|
    by_cases hz' : z∈Ioo (-1:ℝ) 0
    · rw [show J z=z from indicator_of_mem hz' _,Real.norm_eq_abs,min_eq_right (show |z| ≤ (1:ℝ) by rw [abs_of_neg hz'.2]; linarith [hz'.1])]
    · rw [show J z=0 from indicator_of_notMem hz' _,norm_zero]
      exact le_min zero_le_one (abs_nonneg _)
  have hExp : Continuous (fun y : ℝ=>Real.exp (-r*y)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hF (z : ℝ) (hz : z<0) : (∫ y in Ioo (0:ℝ) (-z),Real.exp (-r*y)) =
      -B z/r-J z := by
    have h₁ (y : ℝ) : HasDerivAt (fun y : ℝ=>Real.exp (-r*y)/(-r)) (Real.exp (-r*y)) y := by
      simpa only [id_eq,mul_one,mul_div_cancel_right₀ _ (neg_ne_zero.mpr hr.ne')] using
        (((hasDerivAt_id y).const_mul (-r)).exp.div_const (-r))
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (neg_nonneg.mpr hz.le),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>h₁ y) (hExp.intervalIntegrable _ _)]
    simp only [mul_zero,Real.exp_zero,neg_mul_neg]
    by_cases H : -1<z
    · simp only [B,J,indicator_of_mem (show z∈Ioo (-1:ℝ) 1 from ⟨H,hz.trans zero_lt_one⟩),
        indicator_of_mem (show z∈Ioo (-1:ℝ) 0 from ⟨H,hz⟩),mul_one]
      field_simp
      ring
    · simp only [B,J,indicator_of_notMem (show z∉Ioo (-1:ℝ) 1 from fun h=>H h.1),
        indicator_of_notMem (show z∉Ioo (-1:ℝ) 0 from fun h=>H h.1),mul_zero,sub_zero]
      ring
  have hFe : (fun z=>∫ y in Ioo (0:ℝ) (-z),Real.exp (-r*y)) =ᵐ[ν] fun z=>-B z/r-J z :=
    hNeg.mono fun _ h=>hF _ h
  have hFI : Integrable (fun z=>∫ y in Ioo (0:ℝ) (-z),Real.exp (-r*y)) ν :=
    ((hb.neg.div_const r).sub hJ).congr hFe.symm
  obtain ⟨hi',hE⟩ := Bridges.negativeTailWeightedTonelli ν X.ν_Ici hB _ hExp.measurable
    (fun _ _=>Real.exp_nonneg _)
    (fun a ha=>(hExp.intervalIntegrable 0 a).1.mono_set Ioo_subset_Ioc_self) hFI
  refine ⟨hi',?_⟩
  have Hsub := integral_sub (hb.neg.div_const r) hJ
  simp only [Pi.neg_apply] at Hsub
  rw [hE,integral_congr_ae hFe,Hsub]
  simp_rw [div_eq_mul_inv,integral_mul_const,integral_neg,show (∫ z,J z ∂ν)=(∫ z in Ioo (-1:ℝ) 0,z ∂ν) from
    integral_indicator measurableSet_Ioo]
  have hψ : X.ψ r=X.c*r+(∫ z,B z ∂ν) := by
    change X.c*r+X.σ^2*r^2/2+(∫ z,B z ∂ν.restrict (Iio 0))=_
    rw [hνr,hBV.1]; ring
  rw [hψ]
  unfold SpectrallyNegativeLevy.drift
  change _=X.c-(∫ z in Ioo (-1:ℝ) 0,z ∂ν)-(X.c*r+(∫ z,B z ∂ν))*r⁻¹
  field_simp
  ring
