-- Prove2me | solution 1 for LefebvreLemmas.alg_symmetric_sq_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:40:14.537537+00:00
-- url     : https://prove2.me/submissions/6b0bcf65-24f5-4e63-a33f-86efa0e0ff92

import Mathlib

set_option autoImplicit false
theorem solution {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hsym : A.transpose = A)
    (hA : A * A = 0) : A = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hsym] using hA
