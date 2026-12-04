-- Prove2me | solution 1 for LefebvreLemmas.alg_two_by_two_trace_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:44:09.676721+00:00
-- url     : https://prove2.me/submissions/af94ea28-2e85-4a80-8734-b0a973d9367a

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
