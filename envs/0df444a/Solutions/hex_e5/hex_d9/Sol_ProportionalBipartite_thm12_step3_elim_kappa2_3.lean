-- Prove2me | solution 3 for ProportionalBipartite.thm12_step3_elim_kappa2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.089554+00:00
-- url     : https://prove2.me/submissions/94fe640b-6529-4f35-825d-c7892491487c

import Mathlib
import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams
theorem solution (k s_size a1 a2 w1 w2 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2)
    (hw1 : w1 + a1 ≤ k) (hw2 : w2 + a2 ≤ k)
    (hU : 2 * k + w1 + w2 ≤ 2 * s_size)
    (hB1 : s_size + 2 * (k - a1 - w1) ≤ 2 * k - 3)
    (hB2 : s_size + 2 * (k - a2 - w2) ≤ 2 * k - 3) : False := by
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
