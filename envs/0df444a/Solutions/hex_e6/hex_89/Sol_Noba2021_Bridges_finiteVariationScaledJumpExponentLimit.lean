-- Prove2me | solution 1 for Noba2021.Bridges.finiteVariationScaledJumpExponentLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:25:16.406472+00:00
-- url     : https://prove2.me/submissions/f08bacc0-458a-4e5a-9969-cee115585e6c

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : Integrable (fun z : ℝ => |z|) ν) (ξ : ℝ) :
    Tendsto (fun t : ℝ => (t:ℂ)*(∫ z, Complex.exp (Complex.I*((ξ*z/t:ℝ):ℂ))-1 ∂ν))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let G (t z : ℝ) : ℂ := (t:ℂ)*(Complex.exp (Complex.I*((ξ*z/t:ℝ):ℂ))-1)
  have hm (t : ℝ) : AEStronglyMeasurable (G t) ν := by unfold G; fun_prop
  have hb (t : ℝ) (ht : 0<t) (z : ℝ) : ‖G t z‖≤|ξ| * |z| := by
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have H := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=ξ*z/t)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,abs_mul] at H
    exact (mul_le_mul_of_nonneg_left H ht.le).trans_eq (by field_simp [ht.ne'])
  have hp (z : ℝ) : Tendsto (fun t => G t z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H : Tendsto (fun t : ℝ => 2*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have H' : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using H'.const_mul (2:ℝ)
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ H
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0<t := ht
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    have hn : ‖Complex.exp (Complex.I*((ξ*z/t:ℝ):ℂ))‖=1 := by rw [Complex.norm_exp]; simp
    have Hd := norm_sub_le (Complex.exp (Complex.I*((ξ*z/t:ℝ):ℂ))) (1:ℂ)
    rw [hn,norm_one] at Hd
    exact (mul_le_mul_of_nonneg_left Hd hp.le).trans_eq (by ring)
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂ν, ‖G t z‖≤ |ξ| * |z| := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall (hb t ht)
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=ν) (F:=G)
    (f:=fun _ : ℝ => (0:ℂ)) (fun z => |ξ| * |z|) (Eventually.of_forall hm)
    hdom (hν.const_mul _)
    (Eventually.of_forall hp)
  simp_rw [G,integral_const_mul,integral_zero] at H
  exact H
