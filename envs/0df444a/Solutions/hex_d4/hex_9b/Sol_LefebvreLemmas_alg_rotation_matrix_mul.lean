-- Prove2me | solution 1 for LefebvreLemmas.alg_rotation_matrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:44:13.504806+00:00
-- url     : https://prove2.me/submissions/c14882ef-a7ca-48ee-9ecf-f04552df8d84

import Mathlib

set_option autoImplicit false
theorem solution (a b : ℝ) :
    !![Real.cos a, -Real.sin a; Real.sin a, Real.cos a] *
        !![Real.cos b, -Real.sin b; Real.sin b, Real.cos b]
      = !![Real.cos (a + b), -Real.sin (a + b); Real.sin (a + b), Real.cos (a + b)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
