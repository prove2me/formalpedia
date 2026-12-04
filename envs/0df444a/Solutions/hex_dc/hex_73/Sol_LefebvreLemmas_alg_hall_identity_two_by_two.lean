-- Prove2me | solution 1 for LefebvreLemmas.alg_hall_identity_two_by_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:26.263947+00:00
-- url     : https://prove2.me/submissions/95ea52a9-2e4f-41e3-81ef-c7c835079478

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R) :
    (A * B - B * A) * (A * B - B * A) * C = C * ((A * B - B * A) * (A * B - B * A)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two] <;> ring
