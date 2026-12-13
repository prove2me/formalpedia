-- Prove2me | solution 2 for KPathInertiaSylvesterCore.thm1_graham_pollak_threshold_determinants_universal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.110374+00:00
-- url     : https://prove2.me/submissions/5709ad8d-7c6a-46be-8f39-c593356d3b7d

import Mathlib
theorem solution (k : Nat) (_hk : 3 ≤ k) :
    -- (a) T_{k+1}^{(k)} determinant = antisym(2) * sym2x2(2*k - 2*(k-1)) = 4
    ((2 : Int) * ((2 : Int) * (k : Int) - 2 * ((k : Int) - 1)) = 4) ∧
    -- (b) T_{k+2}^{(k)} 3x3 symmetric Gram determinant = 7 - k
    (let ki : Int := (k : Int)
     let detT : Int :=
       2 * (3 * (ki - 1) - 2 * (ki - 2)) - 1 * ((ki - 1) - 2 * (ki - 2)) + (ki - 2) * (2 - 6)
     detT = 7 - ki ∧ (detT = 0 ↔ k = 7) ∧ (8 ≤ k → detT < 0)) ∧
    -- (c) B_{k+2}^{(k)} 4x4 bordered symmetric determinant (reduced to 3x3 cofactor) = k - 8
    (let ki : Int := (k : Int)
     let detB : Int :=
       (ki - 3) * (-2 + 6) - (ki - 3) * (-4 + 2) - (ki - 2) * (6 - 1)
     detB = ki - 8 ∧ (detB = 0 ↔ k = 8) ∧ (9 ≤ k → 0 < detB)) := by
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
