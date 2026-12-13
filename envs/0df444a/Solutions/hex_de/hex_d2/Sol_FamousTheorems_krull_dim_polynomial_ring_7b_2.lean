-- Prove2me | solution 2 for FamousTheorems.krull_dim_polynomial_ring_7b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:01:25.060006+00:00
-- url     : https://prove2.me/submissions/ecc76698-f5e1-4ccd-ba39-6c1499112b63

import Mathlib
theorem solution (R : Type*) [CommRing R] [IsNoetherianRing R] : ringKrullDim (Polynomial R) = ringKrullDim R + 1 := by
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
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
