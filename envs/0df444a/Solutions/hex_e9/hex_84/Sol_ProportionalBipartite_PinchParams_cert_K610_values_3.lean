-- Prove2me | solution 3 for ProportionalBipartite.PinchParams.cert_K610_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:05.013584+00:00
-- url     : https://prove2.me/submissions/2fd7b4dd-1c14-4a5e-91c2-7636a67506ee

import Mathlib
import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams
theorem solution :
    K610Params.a = 6 ∧ K610Params.b = 10 ∧ K610Params.k = 8 ∧
    K610Params.q = 4 ∧ K610Params.j0 = 2 ∧ K610Params.p = 5 := by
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
