-- Prove2me | solution 2 for HypergraphSreChasm.gl6_orbit_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:52.536101+00:00
-- url     : https://prove2.me/submissions/c8a659f2-0390-42aa-aad6-1e28ef6edc2b

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    let gl6 : Nat := 63 * 62 * 60 * 56 * 48 * 32
    gl6 = 20158709760 ∧
    (1 + 1395 + 54684 + 357120 + 166656 + 468720 : Nat) = 2 ^ 20 ∧
    gl6 % 1 = 0 ∧ gl6 % 1395 = 0 ∧ gl6 % 54684 = 0 ∧
    gl6 % 357120 = 0 ∧ gl6 % 166656 = 0 ∧ gl6 % 468720 = 0 := by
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
