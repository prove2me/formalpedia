-- Prove2me | solution 2 for LefebvreLemmas.ineq_napier
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:52.738477+00:00
-- url     : https://prove2.me/submissions/5b21ea81-6bd2-4e52-96a2-4a33965410c8

import Mathlib

set_option autoImplicit false

theorem solution (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    a < (b - a) / (Real.log b - Real.log a) ∧ (b - a) / (Real.log b - Real.log a) < b := by
  have hb : 0 < b := by linarith
  have ht : 1 < b / a := (one_lt_div ha).2 hab
  have ht0 : 0 < b / a := by positivity
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hL : 0 < Real.log (b / a) := Real.log_pos ht
  have u := Real.log_lt_sub_one_of_pos ht0 (ne_of_gt ht)
  have l := Real.log_lt_sub_one_of_pos (inv_pos.2 ht0) (inv_lt_one_of_one_lt₀ ht).ne
  rw [Real.log_inv] at l
  rw [hlog]
  constructor
  · rw [lt_div_iff₀ hL]
    have h1 : a * Real.log (b / a) < a * (b / a - 1) := mul_lt_mul_of_pos_left u ha
    have e : a * (b / a - 1) = b - a := by rw [mul_sub, mul_div_cancel₀ b ha.ne', mul_one]
    linarith
  · rw [div_lt_iff₀ hL]
    have h1 : b * (1 - (b / a)⁻¹) < b * Real.log (b / a) := mul_lt_mul_of_pos_left (by linarith) hb
    have e : b * (1 - (b / a)⁻¹) = b - a := by
      rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ a hb.ne']
    linarith
