-- Prove2me | solution 2 for YMKStringTensions.five_subset_charge_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:44.990624+00:00
-- url     : https://prove2.me/submissions/6d23f039-12ac-4c12-9243-363b90f66671

import Mathlib
import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions
theorem solution (q0 s1 s2 s3 s4 p0 : Nat)
    (h1 : q0 <= s1) (h2 : q0 <= s2) (h3 : q0 <= s3) (h4 : q0 <= s4) (h5 : q0 <= p0) :
    5 * q0 <= s1 + s2 + s3 + s4 + p0 := by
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
