-- Prove2me | solution 1 for Cao2026.lemma21
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:06:52.41381+00:00
-- url     : https://prove2.me/submissions/7557bcd2-9d05-408c-ab24-695e21fad107

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

open Cao2026 in
open Polynomial Matrix in
theorem solution :
    D4.charpoly = C (1 / 20 : ℝ) * ((X - 1) * (2 * X - 1) * (10 * X ^ 2 + 3 * X - 5)) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Matrix.charmatrix_apply, D4, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.diagonal_apply]
  simp [Fin.succAbove, Fin.lt_def, Matrix.cons_val, Fin.ext_iff]
  simp only [map_ofNat, map_sub, map_add, map_zero, Polynomial.C_ofNat]
  have h : (20 : ℝ[X]) * C (20 : ℝ)⁻¹ - 1 = 0 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  linear_combination (-X ^ 4 + 6 * X ^ 2 * C (20 : ℝ)⁻¹ + 18 * X * C (20 : ℝ)⁻¹ - 100 * C (20 : ℝ)⁻¹ ^ 2 - 5 * C (20 : ℝ)⁻¹) * h
