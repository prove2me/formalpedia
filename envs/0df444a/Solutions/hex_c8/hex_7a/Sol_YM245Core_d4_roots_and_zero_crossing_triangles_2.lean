-- Prove2me | solution 2 for YM245Core.d4_roots_and_zero_crossing_triangles
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.823365+00:00
-- url     : https://prove2.me/submissions/4c6e9490-492c-4d11-884f-1f7c18804c8e

import Mathlib
import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core
theorem solution :
    d4Roots.length = 24 ∧
    d4PosRootsPure.length = 12 ∧
    allL isD4Root d4Roots = true ∧
    allL (fun r => Nat.beq (countTrisFor r) 8) d4Roots = true ∧
    totalOrderedTris = 192 ∧
    allIncidentTrisSpanLe1 = true := by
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
