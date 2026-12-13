-- Prove2me | solution 2 for PionDecayPcacCerts.thm_polyakov_blindness_and_screening
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:28.368142+00:00
-- url     : https://prove2.me/submissions/8111821d-4d04-4149-a5ad-593d2562350b

import Mathlib
import Definitions.hex_f2.hex_ea.Def_PionDecayPcacCerts_9SMRRS

open PionDecayPcacCerts
theorem solution : checkPolyakovBlindnessAndScreening = true := by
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
