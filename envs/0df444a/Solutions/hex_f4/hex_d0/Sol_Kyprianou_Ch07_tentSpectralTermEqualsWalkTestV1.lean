-- Prove2me | solution 1 for Kyprianou.Ch07.tentSpectralTermEqualsWalkTestV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:59:32.492497+00:00
-- url     : https://prove2.me/submissions/77788c82-9f23-4ce2-a045-bff415dbf38d

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
open MeasureTheory
open Set Filter
open scoped BigOperators
set_option autoImplicit false

theorem solution (M : Measure ℝ) [IsProbabilityMeasure M]
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (∫ θ in Icc (-δ) δ, (δ-|θ|)*(charFun M θ^n).re) =
      ∫ z : Fin n → ℝ, (∫ θ in Icc (-δ) δ, (δ-|θ|)*Real.cos (θ*(∑ i, z i)))
        ∂(Measure.pi fun _ => M) := by
  have finiteProductRealSumCharFunPowV2
      (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (θ : ℝ) :
      charFun ((Measure.pi (fun _ : Fin n => μ)).map (fun z => ∑ i, z i)) θ =
        charFun μ θ ^ n := by
    let f (x : ℝ) := Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)
    have hf : Measurable f := by fun_prop
    have hSum : Measurable (fun z : Fin n → ℝ => ∑ i, z i) := by fun_prop
    rw [charFun_apply_real, charFun_apply_real]
    change (∫ x, f x ∂Measure.map _ _) = (∫ x, f x ∂μ) ^ n
    rw [integral_map hSum.aemeasurable hf.aestronglyMeasurable]
    have he : (fun z : Fin n → ℝ => f (∑ i, z i)) = fun z => ∏ i, f (z i) := by
      funext z
      unfold f
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [he]
    simpa using (integral_fintype_prod_eq_pow (μ := μ) (f := f) (ι := Fin n))
  let P := Measure.pi (fun _ : Fin n => M)
  let Q := (volume : Measure ℝ).restrict (Icc (-δ) δ)
  let S (z : Fin n → ℝ) := ∑ i, z i
  let w (θ : ℝ) := δ-|θ|
  let f (p : ℝ × (Fin n → ℝ)) := w p.1 * Real.cos (p.1*S p.2)
  have hQ : IsFiniteMeasure Q := ⟨by simp [Q,Real.volume_Icc]⟩
  have hS : Continuous S := continuous_finset_sum _ (fun _ _ => continuous_apply _)
  have hfm : Measurable f := by
    exact ((continuous_const.sub continuous_abs).comp continuous_fst |>.mul
      (Real.continuous_cos.comp (continuous_fst.mul (hS.comp continuous_snd)))).measurable
  have hfi : Integrable f (Q.prod P) := by
    have hAE : ∀ᵐ t ∂(Q.prod P), t.1 ∈ Icc (-δ) δ := by
      have hh := measurePreserving_fst (μ := Q) (ν := P)
      have hi : ∀ᵐ θ ∂Q, θ ∈ Icc (-δ) δ := ae_restrict_mem measurableSet_Icc
      rw [← hh.map_eq] at hi
      exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp hi
    refine (integrable_const (μ := Q.prod P) δ).mono' hfm.aestronglyMeasurable ?_
    filter_upwards [hAE] with t ht
    have hw0 : 0 ≤ w t.1 := sub_nonneg.mpr (abs_le.mpr ht)
    have hwle : w t.1 ≤ δ := sub_le_self _ (abs_nonneg _)
    rw [show f t = w t.1 * Real.cos (t.1*S t.2) from rfl, Real.norm_eq_abs,abs_mul,
      abs_of_nonneg hw0]
    have hcos := abs_le.mpr ⟨Real.neg_one_le_cos (t.1*S t.2),Real.cos_le_one (t.1*S t.2)⟩
    exact (mul_le_of_le_one_right hw0 hcos).trans hwle
  have hμ (θ : ℝ) :
      (charFun M θ^n).re = ∫ z : Fin n → ℝ, Real.cos (θ*S z) ∂P := by
    rw [← finiteProductRealSumCharFunPowV2 M n θ, charFun_apply_real]
    let F (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
    have hFm : Measurable F := by fun_prop
    change (∫ y, F y ∂(P.map S)).re = _
    rw [integral_map hS.measurable.aemeasurable hFm.aestronglyMeasurable]
    have hfi' : Integrable (F ∘ S) P := by
      apply (integrable_const (μ := P) (1:ℝ)).mono' (hFm.comp hS.measurable).aestronglyMeasurable
      exact Eventually.of_forall fun z => by simp [F,Function.comp_def,Complex.norm_exp]
    have hfe : Integrable (fun z => F (S z)) P := hfi'
    have hr : (∫ z, (F (S z)).re ∂P) = (∫ z, F (S z) ∂P).re := integral_re hfe
    rw [← hr]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [F,Function.comp_def,Complex.exp_re]
  change (∫ θ, w θ*(charFun M θ^n).re ∂Q) = ∫ z, (∫ θ, f (θ,z) ∂Q) ∂P
  have h := integral_integral_swap (f := fun θ z => f (θ,z)) hfi
  rw [← h]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  change w θ * (charFun M θ ^ n).re = ∫ z, f (θ,z) ∂P
  rw [hμ,← integral_const_mul]
