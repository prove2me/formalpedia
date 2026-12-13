-- Prove2me | solution 2 for StabilizerChromaticChasm.pure_b0_n4_odd_edge_parity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:14.386836+00:00
-- url     : https://prove2.me/submissions/8dedbbd4-966a-406d-96d6-031777195c66

import Mathlib
import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm
theorem solution :
    (4 + 6 : Nat) = 10 ∧ 3 % 2 = 1 ∧ 5 % 2 = 1 ∧ (2 : Nat) < 16 := by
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
