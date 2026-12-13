-- Prove2me | solution 2 for BealCycle19.x0_15_and_x0_21_v3_j_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:05.420672+00:00
-- url     : https://prove2.me/submissions/cff6542f-e8c7-4769-b477-35b5dc12be24

import Mathlib
theorem solution (vz : Int) (hv : 0 ≤ vz) :
    ((25 : Int) ^ 3 - 1475 ^ 2 = 1728 * (-1250) ∧
     (6025 : Int) ^ 3 - 467675 ^ 2 = 1728 * (-5000) ∧
     (145 : Int) ^ 3 - (-2105) ^ 2 = 1728 * (-800) ∧
     (-1055 : Int) ^ 3 - 15535 ^ 2 = 1728 * (-819200) ∧
     (25 : Int) % 3 ≠ 0 ∧ (6025 : Int) % 3 ≠ 0 ∧ (145 : Int) % 3 ≠ 0 ∧ (-1055 : Int) % 3 ≠ 0 ∧
     (-1250 : Int) % 3 ≠ 0 ∧ (-5000 : Int) % 3 ≠ 0 ∧ (-800 : Int) % 3 ≠ 0 ∧ (-819200 : Int) % 3 ≠ 0 ∧
     (225 : Int) ^ 3 - 3537 ^ 2 = 1728 * (-648) ∧
     (225 : Int) % 9 = 0 ∧ (225 : Int) % 27 ≠ 0 ∧ (-648 : Int) % 81 = 0 ∧ (-648 : Int) % 243 ≠ 0 ∧
     (-1215 : Int) ^ 3 - 6561 ^ 2 = 1728 * (-1062882) ∧
     (-1215 : Int) % 243 = 0 ∧ (-1215 : Int) % 729 ≠ 0 ∧ (-1062882 : Int) % 531441 = 0 ∧ (-1062882 : Int) % 1594323 ≠ 0 ∧
     (4545 : Int) ^ 3 - 622431 ^ 2 = 1728 * (-169869312) ∧
     (4545 : Int) % 9 = 0 ∧ (4545 : Int) % 27 ≠ 0 ∧ (-169869312 : Int) % 81 = 0 ∧ (-169869312 : Int) % 243 ≠ 0 ∧
     (465345 : Int) ^ 3 - 317440863 ^ 2 = 1728 * (-68024448) ∧
     (465345 : Int) % 243 = 0 ∧ (465345 : Int) % 729 ≠ 0 ∧ (-68024448 : Int) % 531441 = 0 ∧ (-68024448 : Int) % 1594323 ≠ 0) ∧
    (4 + 3 * vz ≥ 4 ∧ 5 + 3 * vz ≥ 5 ∧
     4 + 3 * vz ≠ 0 ∧ 4 + 3 * vz ≠ 2 ∧ 4 + 3 * vz ≠ 3 ∧
     5 + 3 * vz ≠ 0 ∧ 5 + 3 * vz ≠ 2 ∧ 5 + 3 * vz ≠ 3) := by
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
