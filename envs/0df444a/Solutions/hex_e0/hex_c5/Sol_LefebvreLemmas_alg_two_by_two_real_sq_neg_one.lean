-- Prove2me | solution 1 for LefebvreLemmas.alg_two_by_two_real_sq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:44:28.7151+00:00
-- url     : https://prove2.me/submissions/5be58678-98bf-4ff9-9b47-ee6fc5862c9f

import Mathlib

set_option autoImplicit false

theorem solution (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A * A = -1) : A.trace = 0 ∧ A.det = 1 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have ht : A 0 0 + A 1 1 = 0 := by
    by_contra ht
    have hb : A 0 1 = 0 := by
      have e : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp e).resolve_right ht
    have ha : A 0 0 * A 0 0 = -1 := by linear_combination h00 - A 1 0 * hb
    nlinarith [mul_self_nonneg (A 0 0)]
  refine ⟨ht, ?_⟩
  have hd : A 1 1 = -A 0 0 := by linear_combination ht
  rw [hd]
  linear_combination -h00
