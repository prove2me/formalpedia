-- Prove2me | solution 1 for ChoresWMMS.optimal_parameters_bracket
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:54:02.42004+00:00
-- url     : https://prove2.me/submissions/9301d68a-0f54-4f02-b511-dda0a75259a1

import Theorems.hex_bb.hex_a9.Thm_ChoresWMMS_eq32_root_bracket

open Real

theorem solution (x : ℝ) (hx : 1 < x) (h : x ^ 2 = (1 + x) * (1 + Real.log x)) :
    1.1 < Real.exp ((2 + Real.log x) / x - 1) ∧ Real.exp ((2 + Real.log x) / x - 1) < 1.11 ∧
      3.01 < Real.exp ((2 + Real.log x) / x - 1) * x ∧
      Real.exp ((2 + Real.log x) / x - 1) * x < 3.05 ∧
      x * (1 + Real.log (Real.exp ((2 + Real.log x) / x - 1))) = 2 + Real.log x := by
  obtain ⟨h1, h2⟩ := ChoresWMMS.eq32_root_bracket x hx h
  have hx0 : 0 < x := by linarith
  -- log bounds
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  have hy : 0 < x / Real.exp 1 := div_pos hx0 (Real.exp_pos 1)
  have hl1 := Real.one_sub_inv_le_log_of_pos hy
  have hl2 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div hx0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hl1 hl2
  rw [inv_div] at hl1
  have hA : Real.exp 1 / x < 2.7182818286 / 2.74 := by
    rw [div_lt_div_iff₀ hx0 (by norm_num)]; nlinarith
  have hB : x / Real.exp 1 < 2.745 / 2.7182818283 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]; nlinarith
  have hlo : 1.0079 < Real.log x := by norm_num at hA ⊢; linarith
  have hhi : Real.log x < 1.0099 := by norm_num at hB ⊢; linarith
  set y := (2 + Real.log x) / x - 1 with hydef
  have hylo : 0.0956 < y := by
    rw [hydef, lt_sub_iff_add_lt, lt_div_iff₀ hx0]; nlinarith
  have hyhi : y < 0.0986 := by
    rw [hydef, sub_lt_iff_lt_add, div_lt_iff₀ hx0]; nlinarith
  have hexp_lo : 1.1 < Real.exp y := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y by linarith)
    nlinarith
  have hexp_hi : Real.exp y < 1.11 := by
    have hneg := Real.add_one_le_exp (-y)
    have hpos : 0 < Real.exp (-y) := Real.exp_pos _
    have hmul : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  refine ⟨hexp_lo, hexp_hi, by nlinarith, by nlinarith, ?_⟩
  rw [Real.log_exp, hydef]
  field_simp
  ring
