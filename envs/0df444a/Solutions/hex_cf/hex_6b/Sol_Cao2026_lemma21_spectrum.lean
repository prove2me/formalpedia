-- Prove2me | solution 1 for Cao2026.lemma21_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:33:07.581599+00:00
-- url     : https://prove2.me/submissions/f6c9b9b8-ff91-4edb-ab43-0fcb3bba0533

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

open Cao2026

open Polynomial Matrix in
theorem solution : D4.charpoly = ∏ i, (X - C (Λ4 i)) := by
  have hs : Real.sqrt 209 * Real.sqrt 209 = 209 := Real.mul_self_sqrt (by norm_num)
  -- the two irrational roots multiply out to a rational quadratic
  have hquad : (X - C ((Real.sqrt 209 - 3) / 20) : ℝ[X]) * (X - C ((-Real.sqrt 209 - 3) / 20)) =
      X ^ 2 + C (3 / 10 : ℝ) * X - C (1 / 2 : ℝ) := by
    have h1 : ((Real.sqrt 209 - 3) / 20) + ((-Real.sqrt 209 - 3) / 20) = -(3 / 10 : ℝ) := by ring
    have h2 : ((Real.sqrt 209 - 3) / 20) * ((-Real.sqrt 209 - 3) / 20) = -(1 / 2 : ℝ) := by
      linear_combination (-1 / 400 : ℝ) * hs
    have e : (X - C ((Real.sqrt 209 - 3) / 20) : ℝ[X]) * (X - C ((-Real.sqrt 209 - 3) / 20)) =
        X ^ 2 - C (((Real.sqrt 209 - 3) / 20) + ((-Real.sqrt 209 - 3) / 20)) * X +
          C (((Real.sqrt 209 - 3) / 20) * ((-Real.sqrt 209 - 3) / 20)) := by
      simp only [map_add, map_mul]; ring
    rw [e, h1, h2]
    simp only [map_neg]; ring
  have hR : (∏ i, (X - C (Λ4 i)) : ℝ[X]) =
      (X - C (1:ℝ)) * (X - C (1 / 2 : ℝ)) * (X ^ 2 + C (3 / 10 : ℝ) * X - C (1 / 2 : ℝ)) := by
    rw [Fin.prod_univ_four, ← hquad]
    simp only [Λ4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hR]
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, D4, charmatrix_apply, Fin.succAbove,
    Matrix.submatrix]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_X, eval_C, eval_pow, eval_one]
  ring
