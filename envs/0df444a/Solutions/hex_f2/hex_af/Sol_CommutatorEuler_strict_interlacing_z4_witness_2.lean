-- Prove2me | solution 2 for CommutatorEuler.strict_interlacing_z4_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.892718+00:00
-- url     : https://prove2.me/submissions/1fa843f2-3b7a-4f34-8e83-22ecf0608524

import Mathlib
import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler
theorem solution :
    let rO := fun (n d : Int) => 5 * n * n - 40 * n * d + 2 * d * d
    let rU := fun (n d : Int) => 5 * n * n - 48 * n * d + 3 * d * d
    (rO 0 1 > 0) ∧ (rO 1 18 < 0) ∧ (rO 1 1 < 0) ∧ (rO 17 2 > 0) ∧
    (rU 1 18 > 0) ∧ (rU 1 1 < 0) ∧ (rU 17 2 < 0) ∧ (rU 10 1 > 0) := by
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
