-- Prove2me | solution 1 for Sublemma.MO.mo_333764
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:45.788046+00:00
-- url     : https://prove2.me/submissions/ff20d30c-2074-49bf-9dd6-4b3230258174

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open Polynomial

theorem solution : ∀ n : ℕ, n = 1 ∨ n = 2 →
    ∃ A B C : ℤ[X], 0 < A.natDegree ∧ A ^ 3 + B ^ 3 + C ^ 3 = (n : ℤ[X]) := by
  have c9 : (C (9 : ℤ) : ℤ[X]) = 9 := by simp
  have c6 : (C (6 : ℤ) : ℤ[X]) = 6 := by simp
  rintro n (rfl | rfl)
  · refine ⟨C 9 * X ^ 4, 3 * X - 9 * X ^ 4, 1 - 9 * X ^ 3, ?_, ?_⟩
    · rw [natDegree_C_mul_X_pow 4 (9 : ℤ) (by norm_num)]
      norm_num
    · rw [c9]
      push_cast
      ring
  · refine ⟨C 6 * X ^ 3 + 1, 1 - 6 * X ^ 3, -(6 * X ^ 2), ?_, ?_⟩
    · have h : (C (6 : ℤ) * X ^ 3 + 1 : ℤ[X]) = C 6 * X ^ 3 + C 1 := by simp
      rw [h, natDegree_add_C, natDegree_C_mul_X_pow 3 (6 : ℤ) (by norm_num)]
      norm_num
    · rw [c6]
      push_cast
      ring
