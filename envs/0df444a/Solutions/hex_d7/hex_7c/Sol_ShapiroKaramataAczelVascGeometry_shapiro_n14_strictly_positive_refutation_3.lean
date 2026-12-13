-- Prove2me | solution 3 for ShapiroKaramataAczelVascGeometry.shapiro_n14_strictly_positive_refutation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.134106+00:00
-- url     : https://prove2.me/submissions/0194b2b0-7bc7-46c3-9ab3-996956e43522

import Mathlib
import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution :
    shapiroWitness14.length = 14 ∧
    shapiroWitness14.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness14).2 ∧
    (shapiroSumExact shapiroWitness14).1 < 7 * (shapiroSumExact shapiroWitness14).2 := by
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
