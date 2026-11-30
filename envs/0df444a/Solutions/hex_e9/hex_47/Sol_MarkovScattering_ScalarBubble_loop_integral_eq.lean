-- Prove2me | solution 1 for MarkovScattering.ScalarBubble.loop_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:24:22.584133+00:00
-- url     : https://prove2.me/submissions/b21512e8-2820-40f6-aa0e-8438eb293607

import Theorems.hex_0b.hex_68.Thm_MarkovScattering_ScalarBubble_line_integrable
import Theorems.hex_d0.hex_1a.Thm_MarkovScattering_ScalarBubble_line_integral
import Definitions.hex_d3.hex_ed.Def_MarkovScattering_ScalarBubbleIntegral

set_option autoImplicit false
open MeasureTheory Filter Topology MarkovScattering.ScalarBubble
noncomputable section

private theorem den_pos {a : ℝ} (ha : 0 < a) (k : ℝ) : 0 < a^2+k^2 := by
  positivity

private theorem partial_fractions {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (k : ℝ) :
    line a k * line b k = (2*b*line a k - 2*a*line b k) / (b^2-a^2) := by
  have hd : b^2-a^2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hn.symm)
  unfold line
  field_simp [(den_pos ha k).ne',(den_pos hb k).ne',hd]
  ring

private theorem unequal_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) :
    loopIntegral a b = 2/(a+b) := by
  unfold loopIntegral
  simp_rw [partial_fractions ha hb hn]
  rw [integral_div, integral_sub ((line_integrable ha).const_mul _) ((line_integrable hb).const_mul _),
    integral_const_mul,integral_const_mul,line_integral ha,line_integral hb,sq_sub_sq]
  field_simp [sub_ne_zero.mpr hn.symm,Real.pi_ne_zero,(show a+b ≠ 0 by positivity),
    (show b+a ≠ 0 by positivity)]
  ring

private theorem integral_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (loopIntegral a) b := by
  apply ContinuousAt.div_const
  apply continuousAt_of_dominated (bound := fun k => line a k * (4/b))
  · filter_upwards [lt_mem_nhds hb] with c hc
    have h : Continuous (fun k => line a k * line c k) := by
      unfold line
      fun_prop (disch := intros; positivity)
    exact h.aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show b/2 < b by linarith)] with c hc
    filter_upwards with k
    have hc₀ : 0 < c := by linarith
    have ha₀ : 0 ≤ line a k := div_nonneg (by positivity) (den_pos ha k).le
    have hp₀ : 0 ≤ line c k := div_nonneg (by positivity) (den_pos hc₀ k).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha₀ hp₀)]
    apply mul_le_mul_of_nonneg_left _ ha₀
    change (2*c)/(c^2+k^2) ≤ 4/b
    rw [div_le_div_iff₀ (den_pos hc₀ k) hb]
    nlinarith [mul_pos hc₀ (show 0 < 2*c-b by linarith), sq_nonneg k]
  · exact (line_integrable ha).mul_const _
  · filter_upwards with k
    unfold line
    fun_prop (disch := exact (den_pos hb k).ne')

theorem solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : loopIntegral a b = 2/(a+b) := by
  by_cases he : a = b
  · subst b
    have hEq : (loopIntegral a) =ᶠ[𝓝[>] a] (fun c : ℝ => 2/(a+c)) := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact unequal_integral ha (ha.trans hc) (ne_of_lt hc)
    have h := (integral_continuous ha ha).continuousWithinAt (s := Set.Ioi a)
    have target : ContinuousAt (fun c : ℝ => 2/(a+c)) a := by fun_prop (disch := positivity)
    exact tendsto_nhds_unique (h.tendsto.congr' hEq) target.continuousWithinAt.tendsto
  · exact unequal_integral ha hb he
