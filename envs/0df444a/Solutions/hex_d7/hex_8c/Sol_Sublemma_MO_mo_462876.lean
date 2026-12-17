-- Prove2me | solution 1 for Sublemma.MO.mo_462876
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:47.687544+00:00
-- url     : https://prove2.me/submissions/e9580693-9b42-423f-a073-c1e46fc4a988

import Mathlib
import Definitions.hex_e0.hex_81.Def_Sublemma_Rem_mo_462876

set_option autoImplicit false

open Problem

open Problem Polynomial in
theorem solution : (∀ i j, 0 < A i j) ∧
    A.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [A], ?_⟩
  rw [Matrix.charpoly_fin_two]
  simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]
  rw [mul_sub, ← pow_two, show (C 2 : ℚ[X]) = 1 + 1 by rw [← C_1, ← C_add]; norm_num]
  ring
