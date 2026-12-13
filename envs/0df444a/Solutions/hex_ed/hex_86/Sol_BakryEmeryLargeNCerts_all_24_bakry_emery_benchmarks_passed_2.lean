-- Prove2me | solution 2 for BakryEmeryLargeNCerts.all_24_bakry_emery_benchmarks_passed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:04.037418+00:00
-- url     : https://prove2.me/submissions/454b15b2-b8e3-4e14-8dc7-f641b3193491

import Mathlib
import Definitions.hex_75.hex_a4.Def_BakryEmeryLargeNCerts_9KGS9Y

open BakryEmeryLargeNCerts
theorem solution :
    ((table1Rows.length + table2Rows.length == 24) &&
     checkAllList checkBERow table1Rows &&
     checkAllList checkExact2DRow table2Rows) = true := by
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
