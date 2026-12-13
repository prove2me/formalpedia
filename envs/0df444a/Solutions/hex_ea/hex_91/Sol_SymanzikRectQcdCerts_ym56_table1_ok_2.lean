-- Prove2me | solution 2 for SymanzikRectQcdCerts.ym56_table1_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:06.002619+00:00
-- url     : https://prove2.me/submissions/878d0e54-e5d1-4f58-8052-2228fabc755d

import Mathlib
import Definitions.hex_a7.hex_8f.Def_SymanzikRectQcdCerts_9BB944

open SymanzikRectQcdCerts
theorem solution : allCheck1 = true := by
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
