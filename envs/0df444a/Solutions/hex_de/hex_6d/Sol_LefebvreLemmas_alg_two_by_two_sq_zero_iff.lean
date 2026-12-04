-- Prove2me | solution 1 for LefebvreLemmas.alg_two_by_two_sq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:44:31.879965+00:00
-- url     : https://prove2.me/submissions/b8bc18d5-fe26-4f77-87fb-c19d91465b16

import Mathlib

set_option autoImplicit false

theorem solution {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A * A = 0 ↔ A.trace = 0 ∧ A.det = 0 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    by_cases ht : A 0 0 + A 1 1 = 0
    · refine ⟨ht, ?_⟩
      have hd : A 1 1 = -A 0 0 := by linear_combination ht
      rw [hd]
      linear_combination -h00
    · exfalso
      have hb : A 0 1 = 0 := by
        have e : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
        exact (mul_eq_zero.mp e).resolve_right ht
      have ha : A 0 0 = 0 := by
        have e : A 0 0 * A 0 0 = 0 := by linear_combination h00 - A 1 0 * hb
        exact mul_self_eq_zero.mp e
      have hd : A 1 1 = 0 := by
        have e : A 1 1 * A 1 1 = 0 := by linear_combination h11 - A 1 0 * hb
        exact mul_self_eq_zero.mp e
      exact ht (by rw [ha, hd, add_zero])
  · rintro ⟨ht, hd⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination A 0 0 * ht - hd
        | linear_combination A 0 1 * ht
        | linear_combination A 1 0 * ht
        | linear_combination A 1 1 * ht - hd
