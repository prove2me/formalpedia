-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_exact_exponent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.643483+00:00
-- url     : https://prove2.me/submissions/5d680118-52af-400a-89af-b961ea4cfae2

import Mathlib
import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ
theorem solution (p m c1 : Nat)
    (hcm : c1 ≤ m) (hk : m - c1 ≥ 1) (hsum : c1 + 2 * (m - c1) ≤ p) :
    m + ((p - c1) - (m - c1) - 1) + (2 * (p - c1) - (m - c1)) = 3 * p - m - c1 - 1 ∧
    m + ((p - c1) - (m - c1)) + (2 * (p - c1) - (m - c1)) = 3 * p - m - c1 ∧
    3 * p - m - c1 + 1 ≤ 3 * p ∧
    3 * p ≤ 4 * p := by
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
