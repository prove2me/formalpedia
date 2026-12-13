-- Prove2me | solution 3 for SunflowerBehrendV2.planar_subdivision_semiperimeter_gain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:27.590468+00:00
-- url     : https://prove2.me/submissions/458fd6b1-46e7-4fcd-a5ba-ebb9ee52b031

import Mathlib
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2
theorem solution (a b c e1 e2 : Nat)
    (hgain : c < e1 + e2) :
    a + b + c < a + b + (e1 + e2) ∧
    (a + b + (e1 + e2)) - (a + b + c) = (e1 + e2) - c := by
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
