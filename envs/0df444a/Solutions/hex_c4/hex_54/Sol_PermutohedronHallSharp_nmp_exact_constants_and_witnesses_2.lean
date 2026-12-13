-- Prove2me | solution 2 for PermutohedronHallSharp.nmp_exact_constants_and_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:52.746622+00:00
-- url     : https://prove2.me/submissions/75e9cfe3-fc11-4540-b9b1-fb40b1fa3fab

import Mathlib
import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp
theorem solution :
    (9 ^ 10 > 3 * 8 ^ 10) ∧
    (124 * 4094 < 519156) ∧
    (123446568960 * 3483638676 < 399072960 * 1085570781624) := by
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
