-- Prove2me | solution 2 for ReinhartNDL.cert_imbalance_threshold_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:03.922783+00:00
-- url     : https://prove2.me/submissions/bb51b227-2fc4-4249-bf8e-bd2f1748a1ca

import Mathlib
import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL
theorem solution :
    (21 * 241 * 11 * 2 < 12 * 10000) ∧
    ((21 * 4 * 11 * 2) * (21 * 4 * 11 * 2) * 100 < 3 * (12 * 1000) * (12 * 1000)) := by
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
