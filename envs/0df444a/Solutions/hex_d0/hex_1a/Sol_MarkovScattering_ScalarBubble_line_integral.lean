-- Prove2me | solution 1 for MarkovScattering.ScalarBubble.line_integral
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:23:35.591954+00:00
-- url     : https://prove2.me/submissions/d5709702-fb1e-4286-8eeb-b7dd22058150

import Definitions.hex_d3.hex_ed.Def_MarkovScattering_ScalarBubbleIntegral

set_option autoImplicit false
open MeasureTheory Filter Topology MarkovScattering.ScalarBubble
noncomputable section

private theorem den_pos {a : ℝ} (ha : 0 < a) (k : ℝ) : 0 < a^2+k^2 := by
  positivity

private theorem rescale {a : ℝ} (ha : 0 < a) (k : ℝ) :
    line a k = (2/a) * (1+(k/a)^2)⁻¹ := by
  unfold line
  field_simp [ha.ne', (den_pos ha k).ne']

theorem solution {a : ℝ} (ha : 0 < a) : (∫ k, line a k) = 2*Real.pi := by
  simp_rw [rescale ha]
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  field_simp
