-- Prove2me | solution 2 for HunterOddResolution.n6_n7_n8_bifurcation_sign_change
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.665619+00:00
-- url     : https://prove2.me/submissions/3675924d-a3fe-4c31-8839-17d2edd71d51

import Mathlib
theorem solution :
    -- For (p, 1) with ratio t = num/den, h0=1, h1=p-t, h2=p(p+1)/2 - p*t + t^2, etc.
    -- At n=7, p=6, t=4: delta_u_num = norm2*(h2 + 2*h1 + 3*h0) - 4*h4 = 0 (already checked!)
    -- At n=8, p=7, t=461/100: check delta_u < 0 via cleared integer evaluation!
    let eval_delta_num (p num den : Int) : Int :=
      let h0 := den^4
      let h1 := (p * den - num) * den^3
      let h2 := (p * (p + 1) / 2 * den^2 - p * den * num + num^2) * den^2
      let h4 := (p * (p + 1) * (p + 2) * (p + 3) / 24 * den^4
                - p * (p + 1) * (p + 2) / 6 * den^3 * num
                + p * (p + 1) / 2 * den^2 * num^2
                - p * den * num^3 + num^4)
      let norm2 := p * den^2 + num^2
      norm2 * (h2 + 2 * h1 + 3 * h0) - 4 * den^2 * h4
    eval_delta_num 5 340 100 > 0 ∧
    eval_delta_num 6 400 100 = 0 ∧
    eval_delta_num 7 461 100 < 0 := by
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
