-- Prove2me | solution 2 for YMGWWPhase.cert_weak_n4_l1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:36.985301+00:00
-- url     : https://prove2.me/submissions/fab3471e-e48a-4cee-8962-2df942712fa3

import Mathlib
import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase
theorem solution : weakCertValid 891380 891381 903426 1337434 293353 287682 = true := by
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
