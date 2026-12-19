-- Prove2me | solution 1 for PrimeGap186.dickman_laplace_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:59:29.639229+00:00
-- url     : https://prove2.me/submissions/0d173ae8-fbf0-4dee-afa2-83c4c64b8b6f

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_82.hex_3b.Thm_PrimeGap186_euler_log_moment
open MeasureTheory Set Filter Real PrimeGap186
open scoped Topology
set_option maxHeartbeats 1500000 in
theorem solution (L : ℝ → ℝ) (hz : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt L ((Real.exp (-s) - 1) / s * L s) s) :
    Tendsto (fun s => s * L s) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  let f := fun t : ℝ => log t * exp (-t)
  let J := fun s : ℝ => ∫ t in (0:ℝ)..s, f t
  let H := fun s : ℝ => log s * (1 - exp (-s)) - J s
  let G := fun s : ℝ => L s * exp (H s)
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by fun_prop)
  have hj : Continuous J := intervalIntegral.continuous_primitive hi 0
  have hh (s : ℝ) (hs : 0 < s) : HasDerivAt H ((1-exp (-s))/s) s := by
    have hc : ContinuousAt f s := (continuousAt_log hs.ne').mul (by fun_prop)
    have hm : StronglyMeasurableAtFilter f (𝓝 s) :=
      (show Measurable f by unfold f; fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
    have dj : HasDerivAt J (f s) s := intervalIntegral.integral_hasDerivAt_right (hi 0 s) hm hc
    have de : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-s) * -1) s :=
      (hasDerivAt_id' s).neg.exp
    convert! ((Real.hasDerivAt_log hs.ne').mul (de.const_sub 1)).sub dj using 1
    unfold f
    ring
  have dg (s : ℝ) (hs : 0 < s) : HasDerivAt G 0 s := by
    convert! (hd s hs).mul (hh s hs).exp using 1
    ring
  have h0 : Tendsto (fun s : ℝ => log s * (1 - exp (-s))) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one
    simp only [Real.rpow_one] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs h1
      exact mul_le_mul_of_nonpos_left (by linarith [Real.add_one_le_exp (-s)])
        (Real.log_nonpos (le_of_lt hs) (le_of_lt h1))
    · filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs h1
      have hp : 0 < s := hs
      exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le (le_of_lt h1))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hj0 : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have hz' : J 0 = 0 := by simp [J]
    simpa only [hz'] using (hj.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hg : Tendsto G (𝓝[>] 0) (𝓝 1) := by
    simpa only [G,H,sub_zero,Real.exp_zero,one_mul] using hz.mul (h0.sub hj0).rexp
  have eq (s : ℝ) (hs : 0 < s) : G s = 1 := by
    apply tendsto_nhds_unique _ hg
    apply (tendsto_const_nhds (x := G s)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (dg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dg x hx).deriv) hs ht
  have hinf : Tendsto f atTop (𝓝 0) := by
    have hu := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact mul_nonneg (Real.log_nonneg hx) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]) (exp_pos _).le
  have jlim : Tendsto J atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    rw [← euler_log_moment.2]
    exact intervalIntegral_tendsto_integral_Ioi 0 euler_log_moment.1 tendsto_id
  have lim := (hinf.add jlim).rexp
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have q : L s = exp (-(H s)) := by
    rw [Real.exp_neg,← one_div,eq_div_iff (Real.exp_pos _).ne']
    exact eq s hs
  rw [q]
  calc
    _ = exp (log s + -(H s)) := by unfold H f; ring_nf
    _ = _ := by rw [Real.exp_add,Real.exp_log hs]
