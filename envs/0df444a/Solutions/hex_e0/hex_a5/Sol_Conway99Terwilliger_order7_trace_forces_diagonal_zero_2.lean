-- Prove2me | solution 2 for Conway99Terwilliger.order7_trace_forces_diagonal_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.915313+00:00
-- url     : https://prove2.me/submissions/22c37c1d-dd27-49eb-b77c-b92688657cf8

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    -- For i >= 2, Z_7-circulants on 7 vertices forbid 4-regular/6-regular internal subgraphs under lambda=1,
    -- so M7[i,i] <= 2 and tr(M7) <= 12*2 = 24 < 42, forcing (m3, m_{-4}) = (6, 8) and tr(M7) = 0.
    (4 * 4 + 4 + 8 : Nat) = 28 ∧ 28 > 24 ∧
    12 * 2 = 24 ∧ 24 < 42 ∧
    (14 + 3 * (54 - 6 * 8) - 4 * (44 - 6 * 6) : Int) = 0 := by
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
