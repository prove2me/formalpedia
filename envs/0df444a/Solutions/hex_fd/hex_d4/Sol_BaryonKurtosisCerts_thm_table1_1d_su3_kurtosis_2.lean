-- Prove2me | solution 2 for BaryonKurtosisCerts.thm_table1_1d_su3_kurtosis
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:08.217542+00:00
-- url     : https://prove2.me/submissions/5dc5abe1-4cf1-4f73-8d64-54d9c06d58cb

import Mathlib
import Definitions.hex_9d.hex_f3.Def_BaryonKurtosisCerts_9Z1B4R

open BaryonKurtosisCerts
theorem solution : checkTable1 = true := by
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
