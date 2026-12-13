-- Prove2me | solution 2 for LiebMarcus.thm_q4_real_pair_raw_matrix_5x5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:14.140481+00:00
-- url     : https://prove2.me/submissions/70ece92f-9eb3-49ed-afab-c22df60e2ee3

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int
theorem solution :
    let H : List (List Int) :=
      [ [ 25,  10, -10,  10, -10],
        [ 10,  25,  17,   4,  -4],
        [-10,  17,  25,  -4,   4],
        [ 10,   4,  -4,  25,  17],
        [-10,  -4,   4,  17,  25] ]
    let C : List (List Int) :=
      [ [ 25,  17,   4,  -4],
        [ 17,  25,  -4,   4],
        [  4,  -4,  25,  17],
        [ -4,   4,  17,  25] ]
    let delta := permInt H - 25 * permInt C
    delta = 3436800 ∧ 3436800 * 625 = 537 * 4000000 ∧ 537 < 625 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
