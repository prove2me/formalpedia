-- Prove2me | solution 3 for SU2Migdal.genus_regularity_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:36.892769+00:00
-- url     : https://prove2.me/submissions/f50a4bd8-f035-4c89-9986-4b8ccebb2d0d

import Mathlib
import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2
theorem solution (g r : Nat) (hg : 2 ≤ g) :
    (2 * (r : Int) - 2 * (g : Int) + 2 < -1 ↔ r ≤ g - 2)
    ∧ (r = g - 1 → 2 * (r : Int) - 2 * (g : Int) + 2 = 0) := by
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
