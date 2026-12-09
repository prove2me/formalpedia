-- Prove2me | solution 1 for Noba2021.Bridges.centeredScaledGeneratorLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:42:18.377284+00:00
-- url     : https://prove2.me/submissions/84fd3da3-0eaa-4e3c-b9b7-a061c53d54b7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (x d e C : ℝ) (hf : Measurable f) (hC : 0 ≤ C)
    (hI : Integrable (fun y : ℝ => y) μ) (hM : ∫ y, y ∂μ = 0)
    (hQ : Integrable (fun y : ℝ => y^2) μ)
    (hTaylor : ∀ y, |f (x+y)-f x-d*y| ≤ C*y^2)
    (hlim : Tendsto (fun u : ℝ => (f (x+u)-f x-d*u)/u^2) (𝓝[≠]0) (𝓝 e)) :
    Tendsto (fun t : ℝ => ((∫ y, f (x+Real.sqrt t*y) ∂μ)-f x)/t)
      (𝓝[>]0) (𝓝 (e*(∫ y, y^2 ∂μ))) := by
  let R (t y : ℝ) := (f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y))/t
  have hm (t : ℝ) : AEStronglyMeasurable (R t) μ := by
    refine Measurable.aestronglyMeasurable ?_
    exact (((hf.comp (measurable_const.add (measurable_const.mul measurable_id))).sub measurable_const).sub
      (measurable_const.mul (measurable_const.mul measurable_id))).div_const _
  have hb (t : ℝ) (ht : 0 < t) (y : ℝ) : ‖R t y‖ ≤ C*y^2 := by
    change ‖(f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y))/t‖ ≤ C*y^2
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    have H := hTaylor (Real.sqrt t*y)
    rw [mul_pow,Real.sq_sqrt ht.le] at H
    exact H.trans_eq (by ring)
  have he (t : ℝ) (ht : 0 < t) :
      (∫ y, R t y ∂μ) = ((∫ y, f (x+Real.sqrt t*y) ∂μ)-f x)/t := by
    have hRI := (hQ.const_mul C).mono' (hm t) (Eventually.of_forall (hb t ht))
    have hg : Integrable (fun y : ℝ => d*(Real.sqrt t*y)) μ := hI.const_mul _ |>.const_mul _
    have hNum : Integrable (fun y => f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y)) μ := by
      have hh := hRI.const_mul t
      have ee : (fun y => t * R t y) = (fun y => f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y)) := by
        funext y
        unfold R
        field_simp [ht.ne']
      rw [← ee]
      exact hh
    have hf' : Integrable (fun y => f (x+Real.sqrt t*y)) μ := by
      have H := (hNum.add hg).add (integrable_const (f x))
      have ee : (fun y => (f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y))+d*(Real.sqrt t*y)+f x) =
          fun y => f (x+Real.sqrt t*y) := by funext y; ring
      exact ee ▸ H
    have H := integral_sub (f := fun y => f (x+Real.sqrt t*y)-f x)
      (g := fun y => d*(Real.sqrt t*y)) (hf'.sub (integrable_const (f x))) hg
    change (∫ y, f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y) ∂μ) = _ at H
    unfold R
    rw [integral_div,H,integral_sub hf' (integrable_const (f x)),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,hM,mul_zero,mul_zero,sub_zero]
  have hpt (y : ℝ) : Tendsto (fun t => R t y) (𝓝[>] (0:ℝ)) (𝓝 (e*y^2)) := by
    by_cases hz : y=0
    · subst y
      simpa only [R,mul_zero,add_zero,sub_self,sub_zero,zero_div,zero_pow,Ne,OfNat.ofNat_ne_zero,
        not_false_eq_true] using tendsto_const_nhds
    · have hS : Tendsto (fun t => Real.sqrt t*y) (𝓝[>] (0:ℝ)) (𝓝[≠]0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · have hcc : Continuous (fun t : ℝ => Real.sqrt t*y) := Real.continuous_sqrt.mul continuous_const
          simpa only [Real.sqrt_zero,zero_mul] using (hcc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_ne_zero (Real.sqrt_pos.mpr (show 0 < t from ht)).ne' hz
      have h := (hlim.comp hS).mul_const (y^2)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : 0 < t := ht
      change ((f (x+Real.sqrt t*y)-f x-d*(Real.sqrt t*y))/(Real.sqrt t*y)^2)*y^2 = _
      rw [mul_pow,Real.sq_sqrt hpos.le]
      unfold R
      field_simp [hpos.ne',hz]
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝[>] (0:ℝ))
    (F:=R) (f:=fun y => e*y^2) (fun y => C*y^2) (Eventually.of_forall hm)
    (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ y ∂μ, ‖R t y‖ ≤ C*y^2 from
      (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono
        (fun t ht => Eventually.of_forall (hb t ht)))
    (hQ.const_mul C) (Eventually.of_forall hpt)
  rw [integral_const_mul] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact he t ht
