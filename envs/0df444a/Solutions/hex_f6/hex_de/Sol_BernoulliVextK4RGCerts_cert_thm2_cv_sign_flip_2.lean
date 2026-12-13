-- Prove2me | solution 2 for BernoulliVextK4RGCerts.cert_thm2_cv_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.948832+00:00
-- url     : https://prove2.me/submissions/fb56643e-58e0-4e49-aac6-39bd0f83235b

import Mathlib
import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts
theorem solution :
    (2 * 2 + 1 < 4 * 2)
    && (3 * 3 + 1 < 4 * 3)
    && checkAllNat 17 (fun i =>
      let N := i + 4
      N * N + 1 > 4 * N)
    && (4 * (4 * 4 + 1 - 4 * 4) == 4)
    && (5 * (5 * 5 + 1 - 4 * 5) == 30)
    && (6 * (6 * 6 + 1 - 4 * 6) == 78)
    && (7 * (7 * 7 + 1 - 4 * 7) == 154) = true := by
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
