-- Prove2me | solution 2 for BornRigidity.d4_simplex_finite_degrees
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.226402+00:00
-- url     : https://prove2.me/submissions/8c69ea6a-1cd3-4a1d-9424-b8b161876e86

import Mathlib
import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity
theorem solution :
    let gs := gSimp4Seq 10
    let target := qNorm 22018975 7340032
    listGetQ gs 0 == qOfNat 16 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 6 == target ∧
    (List.range 9).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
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
