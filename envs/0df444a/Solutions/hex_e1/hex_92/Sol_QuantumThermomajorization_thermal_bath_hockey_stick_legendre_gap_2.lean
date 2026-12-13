-- Prove2me | solution 2 for QuantumThermomajorization.thermal_bath_hockey_stick_legendre_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:25.783413+00:00
-- url     : https://prove2.me/submissions/665e9f59-c6ad-4abf-9ac6-b449ad872365

import Mathlib
theorem solution (Lp Lq tx Ep Eq : Int)
    (hEp : Ep = Lp - tx) (hEq : Lq - tx ≤ Eq) (hviol : Lp < Lq) :
    Lq - Lp ≤ Eq - Ep ∧ 0 < 2 * (Eq - Ep) := by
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
