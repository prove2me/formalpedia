-- Prove2me | solution 2 for BernoulliVextK4RGCerts.cert_thm4_multiscale_weierstrass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.34796+00:00
-- url     : https://prove2.me/submissions/85a49a47-7581-47ea-b83a-93093ba98d1f

import Mathlib
import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts
theorem solution :
    -- 1/64 + 2/4 = 33/64; 1/256 + 1/16 = 17/256
    -- (1/3)*(33/64) + (1/2)*(17/256) = 11/64 + 17/512 = (88 + 17)/512 = 105/512
    -- 1 - 105/512 = 407/512 > 3/4 <=> 407 * 4 > 3 * 512 (1628 > 1536)
    (1 + 32 == 33)
    && (1 + 16 == 17)
    && (11 * 8 + 17 == 105)
    && (512 - 105 == 407)
    && Nat.blt (3 * 512) (407 * 4) = true := by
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
