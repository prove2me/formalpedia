-- Prove2me | solution 1 for Golovanov2026ParallelSum.type_two_one_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:08:46.353045+00:00
-- url     : https://prove2.me/submissions/03793b5f-96fa-4850-9d99-793aaf3cf008

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution :
    let N : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let C : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 1, 0, 0, 0]
    N ^ 4 = 0 ∧ N ^ 3 ≠ 0 ∧ C ^ 2 = E 1 0 ∧ C ^ 3 = 0 ∧ (N + C).det = -1 ∧
      (N + C)⁻¹ = !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, 0] ∧ parallelSum N C = E 1 3 := by
  intro N C
  have hinv : (N + C)⁻¹ = !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, 0] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, hinv, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h; have := congrFun (congrFun h 0) 3
    simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, E, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · have hS : N + C = !![0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, C]
    rw [hS, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  · rw [parallelSum, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, E, Matrix.single, Matrix.mul_apply, Fin.sum_univ_succ]


