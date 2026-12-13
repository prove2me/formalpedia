-- Prove2me | solution 2 for KilledVonMisesBridge.small_beta_rational_closure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.956382+00:00
-- url     : https://prove2.me/submissions/d02af060-411c-438c-bb58-aa6d80458e34

import Mathlib
import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge
theorem solution :
    (1001 ^ 8 * 100 < 101 * 1000 ^ 8) ∧
    (101 * 1000000 < 100 * 4 * 40 ^ 4) ∧
    (2 * 7 ^ 7 < 6 ^ 7 * 40 ^ 4) ∧
    (646 * 101 * 6 ^ 7 * 2 * 1000 < 1000 * 100 * 40 ^ 8) ∧
    (761 * 1000000 < 1000 * 40 ^ 4 * 999999) := by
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
