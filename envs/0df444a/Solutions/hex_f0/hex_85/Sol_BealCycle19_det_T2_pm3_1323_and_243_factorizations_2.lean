-- Prove2me | solution 2 for BealCycle19.det_T2_pm3_1323_and_243_factorizations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.643311+00:00
-- url     : https://prove2.me/submissions/be90e862-5552-4245-92dc-a8826785957f

import Mathlib
theorem solution :
    (54 : Int) = 2 * 3 ^ 3 ∧
    (-24091992 : Int) = -(2 ^ 3 * 3 ^ 11 * 17) ∧
    (24091992 : Int) = 2 ^ 3 * 3 ^ 11 * 17 ∧
    (-50176 : Int) = -(2 ^ 10 * 7 ^ 2) ∧
    (12800 : Int) = 2 ^ 9 * 5 ^ 2 ∧
    (-15661678775500800 : Int) = -(2 ^ 30 * 3 ^ 5 * 5 ^ 2 * 7 ^ 4) ∧
    (3995326218240000 : Int) = 2 ^ 29 * 3 ^ 5 * 5 ^ 4 * 7 ^ 2 ∧
    (-5630973359097428606522852656566540982712008704000000000 : Int) =
      -(2 ^ 70 * 3 ^ 31 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 17 ^ 2 * 31 ^ 2) ∧
    (1436472795688119542480319555246566577222451200000000000 : Int) =
      2 ^ 69 * 3 ^ 31 * 5 ^ 11 * 7 ^ 4 * 11 ^ 2 * 17 ^ 2 * 31 ^ 2 ∧
    (1000000007 : Nat) * 1000000009 * 1000000021 > 2 * (6 ^ 19) ∧
    (1000000000000037 : Nat) * 1000000000000091 * 1000000000000159 * 1000000000000187 *
      1000000000000223 * 1000000000000241 * 1000000000000249 * 1000000000000259 > 2 * (6 ^ 145) := by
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
