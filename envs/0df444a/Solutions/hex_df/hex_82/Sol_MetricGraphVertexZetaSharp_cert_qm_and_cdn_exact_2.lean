-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.cert_qm_and_cdn_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.115821+00:00
-- url     : https://prove2.me/submissions/211e0f4a-129f-4823-8695-4ddc0f66c897

import Mathlib
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp
theorem solution :
    (evalQm 2 1 = 1 ∧ evalQm 3 1 = 6 ∧ evalQm 4 1 = 29 ∧
     evalQm 5 1 = 130 ∧ evalQm 6 1 = 562 ∧ evalQm 7 1 = 2380) ∧
    (3 * evalQm 5 3 = 810 ∧ 3 * evalQm 6 3 = 4218 ∧ 3 * evalQm 7 3 = 21210) ∧
    ([1, 3, 4, 5, 6].all (fun d => [1, 2, 3, 4, 5].all (fun n => 2 * (4 * (d - 1)) ^ n < d * (d * d) ^ n))) = true := by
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
