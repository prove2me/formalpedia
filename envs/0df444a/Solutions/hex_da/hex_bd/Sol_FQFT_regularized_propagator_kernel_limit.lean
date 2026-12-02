-- Prove2me | solution 1 for FQFT.regularized_propagator_kernel_limit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T21:07:36.703322+00:00
-- url     : https://prove2.me/submissions/d9d21407-b2d8-4108-b58e-f5cf220ad850

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

namespace FQFT

theorem fq_int (c a b : ℝ) (hc : c ≠ 0) :
    ∫ τ in a..b, Real.exp (-τ * c) = (Real.exp (-a * c) - Real.exp (-b * c)) / c := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun τ : ℝ => -Real.exp (-τ * c) / c)
      (Real.exp (-x * c)) x := by
    intro x _
    have h := (((hasDerivAt_id x).neg.mul_const c).exp.neg).div_const c
    refine h.congr_deriv ?_
    field_simp
    simp only [Pi.neg_apply, id]
    ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem proper_time_truncation_eq (q Λ T : ℝ) (hq : 0 < q) (hΛ : 0 < Λ) (hT : 1 ≤ T) :
    truncatedProperTimeKernel q Λ T =
      (Real.exp (-q / Λ ^ 2) - Real.exp (-T * (q / Λ ^ 2))) / q := by
  unfold truncatedProperTimeKernel
  have hΛ2 : Λ ^ 2 ≠ 0 := by positivity
  have hc : q / Λ ^ 2 ≠ 0 := by positivity
  rw [fq_int _ _ _ hc]
  have e : -1 * (q / Λ ^ 2) = -q / Λ ^ 2 := by ring
  rw [e]
  field_simp

theorem regularized_propagator_kernel_limit (q Λ : ℝ) (hq : 0 < q) (hΛ : 0 < Λ) :
    Filter.Tendsto (fun T : ℝ => truncatedProperTimeKernel q Λ T)
      Filter.atTop (nhds (regularizedKernel q Λ)) := by
  have hc : 0 < q / Λ ^ 2 := by positivity
  have h1 : Filter.Tendsto (fun T : ℝ => Real.exp (-T * (q / Λ ^ 2))) Filter.atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    have : Filter.Tendsto (fun T : ℝ => T * (q / Λ ^ 2)) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hc
    simpa [neg_mul] using this
  have h2 : Filter.Tendsto (fun T : ℝ => (Real.exp (-q / Λ ^ 2) - Real.exp (-T * (q / Λ ^ 2))) / q)
      Filter.atTop (nhds ((Real.exp (-q / Λ ^ 2) - 0) / q)) :=
    ((tendsto_const_nhds.sub h1).div_const q)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  rw [proper_time_truncation_eq q Λ T hq hΛ hT]

theorem regularized_kernel_tendsto_zero (Λ : ℝ) (hΛ : 0 < Λ) :
    Filter.Tendsto (fun q : ℝ => regularizedKernel q Λ) Filter.atTop (nhds 0) := by
  unfold regularizedKernel
  have h1 : Filter.Tendsto (fun q : ℝ => Real.exp (-q / Λ ^ 2)) Filter.atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    have : Filter.Tendsto (fun q : ℝ => q / Λ ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const (by positivity)
    simpa [neg_div] using this
  exact h1.div_atTop Filter.tendsto_id

end FQFT

theorem solution (q Λ : ℝ) (hq : 0 < q) (hΛ : 0 < Λ) :
    Filter.Tendsto (fun T : ℝ => FQFT.truncatedProperTimeKernel q Λ T)
      Filter.atTop (nhds (FQFT.regularizedKernel q Λ)) :=
  FQFT.regularized_propagator_kernel_limit q Λ hq hΛ
