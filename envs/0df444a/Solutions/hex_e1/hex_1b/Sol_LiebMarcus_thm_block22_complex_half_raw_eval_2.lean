-- Prove2me | solution 2 for LiebMarcus.thm_block22_complex_half_raw_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:12.196723+00:00
-- url     : https://prove2.me/submissions/7f04f3c9-48b3-42aa-a980-a69adeea8a9e

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int
theorem solution :
    let z5 : GInt := ⟨5, 0⟩
    let z3 : GInt := ⟨3, 0⟩
    let b11 : GInt := ⟨2, -2⟩
    let b12 : GInt := ⟨2, 2⟩
    let b21 : GInt := ⟨-2, -2⟩
    let b22 : GInt := ⟨-2, 2⟩
    let H : List (List GInt) :=
      [ [z5, z3, b11, b12],
        [z3, z5, b21, b22],
        [GInt.conj b11, GInt.conj b21, z5, z3],
        [GInt.conj b12, GInt.conj b22, z3, z5] ]
    let pH := permGInt H
    pH.im = 0 ∧ pH.re - 34 * 34 = 512 ∧ 2 * (pH.re - 34 * 34) = 32 * 32 := by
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
