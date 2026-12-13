-- Prove2me | solution 2 for YM227.add_le_add_z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:39.47198+00:00
-- url     : https://prove2.me/submissions/0efd5e76-81af-45a0-b686-f3cee4265860

import Mathlib
import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227
theorem solution {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := by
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
