-- Prove2me | solution 1 for Sublemma.MO.mo_250892
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:32.542565+00:00
-- url     : https://prove2.me/submissions/e77f80b7-426c-4092-8be3-e937c8777d62

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem solution :
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![4,0,0,0; 0,3,0,0; 0,0,2,0; 0,0,0,1]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
  let D : Matrix (Fin 4) (Fin 4) ℝ := !![8,0,0,0; 0,6,0,0; 0,0,4,0; 0,0,0,2]
  Q * Q.transpose = 1 ∧ Q * A * Q.transpose = A ∧
    Q.trace = 0 ∧ A + A = D ∧ (4 + 4 + 1 + 1 : ℝ) < 8 + 6 := by
  intro A Q D
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Q, Matrix.trace, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, D] <;> norm_num
