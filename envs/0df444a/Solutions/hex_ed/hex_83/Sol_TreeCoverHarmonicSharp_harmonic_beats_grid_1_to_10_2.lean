-- Prove2me | solution 2 for TreeCoverHarmonicSharp.harmonic_beats_grid_1_to_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.19648+00:00
-- url     : https://prove2.me/submissions/da3026ee-011a-4be3-8da7-9a960f2a0419

import Mathlib
import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp
theorem solution :
    dirichletD 1 = 1 ∧ dirichletD 2 = 3 ∧ dirichletD 3 = 5 ∧ dirichletD 4 = 8 ∧
    dirichletD 5 = 10 ∧ dirichletD 6 = 14 ∧ dirichletD 7 = 16 ∧ dirichletD 8 = 20 ∧
    dirichletD 9 = 23 ∧ dirichletD 10 = 27 ∧
    ((List.range 10).all fun t =>
      let L := t + 1
      decide (dirichletD L > (L / 2) * ((L + 1) / 2))) = true := by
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
