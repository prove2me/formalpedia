-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.cert_bk_lagrange_all_d3to6_m2to7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.6043+00:00
-- url     : https://prove2.me/submissions/13cc304f-aeed-4a38-95a7-c900a88f9f22

import Mathlib
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp
theorem solution :
    ([3, 4, 5, 6].all (fun d => [2, 3, 4, 5, 6, 7].all (fun m => bkMatchesLagrange d m))) = true ∧
    ([2, 3, 4, 5, 6, 7].all (fun m => 4 * evalQm m 1 + 2 * binomNat (2 * m) m == 4 ^ m)) = true := by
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
