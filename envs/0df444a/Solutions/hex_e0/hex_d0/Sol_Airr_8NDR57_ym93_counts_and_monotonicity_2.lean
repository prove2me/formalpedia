-- Prove2me | solution 2 for Airr_8NDR57.ym93_counts_and_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.319913+00:00
-- url     : https://prove2.me/submissions/fa997047-59d7-4834-aa00-d691021447c8

import Mathlib
import Definitions.hex_4c.hex_c0.Def_MagneticPolarizabilityCerts_8NDR57

open Airr_8NDR57
theorem solution :
    (ieq table1.length 10 && ieq table2.length 6 && ieq table3.length 8 &&
     ilt 857143 918918 &&
     ilt 91854 138670 &&
     ilt 200000000000000 209103575871253) = true := by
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
