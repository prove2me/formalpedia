-- Prove2me | solution 2 for QuantumGraphPowerInertia.thm2_clifford_huang_Qd_polynomial_signs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:32.538791+00:00
-- url     : https://prove2.me/submissions/5bb3eacf-3b8a-471a-894f-85c31b807338

import Mathlib
import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia
theorem solution (d : Int) (hd : d ≥ 3) :
    ((d - 1) + 1 - 2 - d = -2) ∧
    (4 < 16 * (d - 1)) ∧
    (2 * (d - 1) > 0) := by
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
