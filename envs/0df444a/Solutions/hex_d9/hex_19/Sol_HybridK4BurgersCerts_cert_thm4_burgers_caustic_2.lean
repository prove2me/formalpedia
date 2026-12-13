-- Prove2me | solution 2 for HybridK4BurgersCerts.cert_thm4_burgers_caustic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.507162+00:00
-- url     : https://prove2.me/submissions/1762f483-d2a0-47ca-8cca-8374a5dec316

import Mathlib
import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts
theorem solution :
    -- Using exact rational archimedean bound 3141592/10^6 < pi < 3141593/10^6:
    -- pi/4 < 1 <=> pi < 4; and at phi_* = 2*pi/3: 1/2 + pi*sqrt(3)/12 < 1 <=> pi*sqrt(3) < 6 <=> pi^2 * 3 < 36 <=> pi^2 < 12
    -- 3141593^2 * 3 < 36 * 10^12
    (2 * 1 == 2)
    && (10 * 1 == 10)
    && Nat.blt 3141593 4000000
    && Nat.blt (3141593 * 3141593 * 3) (36 * 1000000 * 1000000) = true := by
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
