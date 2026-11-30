-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.mulVec_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T09:10:14.019595+00:00
-- url     : https://prove2.me/submissions/797064d7-2795-4cfe-87fd-80da59303c1f

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

set_option autoImplicit false

theorem solution {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (j : Fin N) :
    ∑ i, A j i * ∑ l, B i l * v l = ∑ l, (A * B) j l * v l := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
