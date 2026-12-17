-- Prove2me | solution 2 for Sublemma.MO.mo_303008
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:10.699874+00:00
-- url     : https://prove2.me/submissions/ed9f3318-f9f8-4ba5-9e18-15f7caa93f95

import Mathlib
import Definitions.hex_61.hex_4d.Def_Sublemma_Rem_mo_303008

set_option autoImplicit false

open Problem

open Problem in
theorem solution : ∀ a b c : ℝ,
    (U a b c).transpose * J * U a b c = J ∧
    U a b c * J * (U a b c).transpose = J := by
  intro a b c
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U, J, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
