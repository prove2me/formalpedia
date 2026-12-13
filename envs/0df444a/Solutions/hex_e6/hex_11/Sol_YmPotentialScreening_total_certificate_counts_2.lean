-- Prove2me | solution 2 for YmPotentialScreening.total_certificate_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:25.763117+00:00
-- url     : https://prove2.me/submissions/0ccc10be-cd4b-49ba-8186-c5ad8319689e

import Mathlib
import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening
theorem solution :
    allCerts.length = 18 ∧
    (allCerts.filter (fun r => r.d = 3)).length = 9 ∧
    (allCerts.filter (fun r => r.d = 4)).length = 9 := by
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
