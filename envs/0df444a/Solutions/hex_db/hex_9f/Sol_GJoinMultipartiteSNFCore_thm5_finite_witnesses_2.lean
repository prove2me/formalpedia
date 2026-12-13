-- Prove2me | solution 2 for GJoinMultipartiteSNFCore.thm5_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:22.715461+00:00
-- url     : https://prove2.me/submissions/33ebfb56-456f-4925-ac66-a9bc1b634860

import Mathlib
import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore
theorem solution :
    (2 ^ 4 * 7 = 2 ^ 3 * 14) ∧
    (4 * 2 ^ (8 - 4 + 1) = 32 * 4) ∧
    (1 * 2 ^ (20 - 4 + 1) * (2 * 4 * 6) = 2 ^ 12 * 4 ^ 3 * 24) ∧
    (16 * (5 * (4 * 8 * 12 * 16) + 2 * (1536 + 768 + 512 + 384)) = 4 * 8 * 8 * 2320) ∧
    (1 + 3 = 4 ∧ 4 * 1 + 3 * 1 = 7) ∧
    (1 + 3 + 2 = 6) ∧
    (1 * 40 = 40) ∧
    (5 * 100 = 500) := by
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
