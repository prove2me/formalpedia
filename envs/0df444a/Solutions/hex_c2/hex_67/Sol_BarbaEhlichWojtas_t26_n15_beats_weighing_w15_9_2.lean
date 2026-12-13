-- Prove2me | solution 2 for BarbaEhlichWojtas.t26_n15_beats_weighing_w15_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:53.488731+00:00
-- url     : https://prove2.me/submissions/f63c2600-ced1-4ade-991b-6a73a0854976

import Mathlib
import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr
theorem solution :
    -- O_15^* has L4 = 57/50 = 1.14, beating W(15,9) (5/3) and O_7^* (~1.2047)
    (57 : Int) * 3 < 5 * 50 ∧ (57 : Int) * 9 < 11 * 50 ∧ (57 : Int) * 5 < 6 * 50 := by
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
