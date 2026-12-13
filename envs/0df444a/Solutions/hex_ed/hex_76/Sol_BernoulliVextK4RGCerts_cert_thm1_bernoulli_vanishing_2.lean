-- Prove2me | solution 2 for BernoulliVextK4RGCerts.cert_thm1_bernoulli_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.055561+00:00
-- url     : https://prove2.me/submissions/faa11c34-8b82-416b-9539-6d322ae130bc

import Mathlib
import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts
theorem solution :
    -- m=4: int_0^1 (1 - 6t + 6t^2) dt = 1 - 3 + 2 = 0 (3 = 1 + 2)
    -- m=6: int_0^1 (1 - 30t + 150t^2 - 240t^3 + 120t^4) dt = 1 - 15 + 50 - 60 + 24 = 0 (1+50+24 == 15+60)
    -- m=8: int_0^1 (1 - 126t + 1806t^2 - 8400t^3 + 16800t^4 - 15120t^5 + 5040t^6) dt
    --      = 1 - 63 + 602 - 2100 + 3360 - 2520 + 720 = 0 (1+602+3360+720 == 63+2100+2520)
    -- Double-trace: (1/8)*(1/2 - 1/3) = 1/48 <=> 1 * 48 == 8 * 6
    (1 + 2 == 3)
    && (1 + 50 + 24 == 15 + 60)
    && (1 + 602 + 3360 + 720 == 63 + 2100 + 2520)
    && (8 * 6 == 48) = true := by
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
