-- Prove2me | solution 2 for MacWilliamsChi2Coding.cert_golay24_and_golay12_macwilliams_pless_chi2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.489595+00:00
-- url     : https://prove2.me/submissions/ddf92cfc-eca4-4f1a-9956-863e33cec6ad

import Mathlib
import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q
theorem solution :
    checkMacWilliams 24 12 2 A_golay24 A_golay24 = true ∧
    checkPlessMoments 24 12 2 A_golay24 A_golay24 = true ∧
    checkChi2Parseval 24 12 2 A_golay24 A_golay24 = true ∧
    checkMacWilliams 12 6 3 A_golay12_3 A_golay12_3 = true ∧
    checkPlessMoments 12 6 3 A_golay12_3 A_golay12_3 = true ∧
    checkChi2Parseval 12 6 3 A_golay12_3 A_golay12_3 = true := by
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
