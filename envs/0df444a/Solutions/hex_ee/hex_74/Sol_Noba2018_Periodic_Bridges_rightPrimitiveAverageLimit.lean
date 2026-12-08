-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.rightPrimitiveAverageLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:39:55.252232+00:00
-- url     : https://prove2.me/submissions/32fa5e44-5824-4ec7-8aec-7675f80bda5b

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (c : ℝ)
    (hI : ∀ x > 0, IntervalIntegrable f volume 0 x)
    (hc : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto (fun x : ℝ => (∫ y in (0 : ℝ)..x, f y)/x)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hE : {y : ℝ | dist (f y) c < ε/2} ∈ 𝓝[>] (0 : ℝ) :=
    Metric.tendsto_nhds.1 hc (ε/2) (by positivity)
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hE
  filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
  have hbound : ‖∫ y in (0 : ℝ)..x, f y-c‖ ≤ (ε/2)*x := by
    have H := norm_integral_le_of_norm_le_const (C:=ε/2) (a:=(0 : ℝ)) (b:=x)
      (f:=fun y => f y-c) (by
        rw [uIoc_of_le hx.1.le]
        intro y hy
        have H' : dist (f y) c < ε/2 := hs ⟨hy.1,hy.2.trans hx.2⟩
        simpa [Real.norm_eq_abs, Real.dist_eq] using H'.le)
    simpa [abs_of_pos hx.1, mul_comm, Real.norm_eq_abs] using H
  have hsplit : (∫ y in (0 : ℝ)..x, f y-c) = (∫ y in (0 : ℝ)..x, f y)-x*c := by
    rw [integral_sub (hI x hx.1) intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have he : (∫ y in (0 : ℝ)..x, f y)/x-c = (∫ y in (0 : ℝ)..x, f y-c)/x := by
    rw [hsplit]
    field_simp [hx.1.ne']
  rw [Real.dist_eq,he,abs_div,abs_of_pos hx.1]
  have hnorm : |∫ y in (0 : ℝ)..x, f y-c| ≤ (ε/2)*x := by simpa [Real.norm_eq_abs] using hbound
  exact ((div_le_iff₀ hx.1).2 hnorm).trans_lt (by linarith)
