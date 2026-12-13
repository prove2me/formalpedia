-- Prove2me | solution 2 for DistanceThreeEigSwitching.thm5_petersen_distance_minimal_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:15.887141+00:00
-- url     : https://prove2.me/submissions/0f90d061-ed71-44ea-bc64-d0c5f7f2e919

import Mathlib
import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching
theorem solution : checkPetersenCubic = true := by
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
