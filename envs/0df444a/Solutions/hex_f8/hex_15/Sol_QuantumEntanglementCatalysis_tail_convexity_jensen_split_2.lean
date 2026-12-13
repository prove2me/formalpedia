-- Prove2me | solution 2 for QuantumEntanglementCatalysis.tail_convexity_jensen_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.589435+00:00
-- url     : https://prove2.me/submissions/919d71d6-de77-47f3-948a-14e5882963c8

import Mathlib
theorem solution (q1 q2 q3 q4 : Int)
    (h12 : q2 ≤ q1) (h23 : q3 ≤ q2) (h34 : q4 ≤ q3) :
    (0 + (q3 + q4)) - 2 * q4 = q3 - q4 ∧
    0 ≤ q3 - q4 ∧
    (q4 + (q2 + q3 + q4)) - 2 * (q3 + q4) = q2 - q3 ∧
    0 ≤ q2 - q3 ∧
    ((q3 + q4) + (q1 + q2 + q3 + q4)) - 2 * (q2 + q3 + q4) = q1 - q2 ∧
    0 ≤ q1 - q2 := by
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
