-- Prove2me | solution 2 for StabilizerExtentGeometry.d2_phase2_primal_dual_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:09.778493+00:00
-- url     : https://prove2.me/submissions/122128e4-8c37-4c5d-820d-5f2952bad655

import Mathlib
import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry
theorem solution (a1 S : Int) (h1 : S ≤ 3 * a1) (h2 : 2 * a1 ≤ S) :
    let t := 3 * a1 - S
    let b1 := S - 2 * a1
    0 ≤ t ∧ 0 ≤ b1 ∧ S - 2 * t = 3 * b1 ∧ (3 * a1 = S → t = 0) ∧ (2 * a1 = S → b1 = 0) := by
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
