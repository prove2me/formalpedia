-- Prove2me | solution 3 for ChiralCurvatureRectification.weyl_heisenberg_n3_barrier_breaking
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.09427+00:00
-- url     : https://prove2.me/submissions/5240c1e1-cf90-45fb-bf01-d4071950d621

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution :
    (∀ i j : Fin 8, rCert i j = ZOmega.conj (rCert j i)) ∧
    (∀ i : Fin 8, (rCert i i).b = 0 ∧ (rCert i i).a > 0) ∧
    (∀ i j : Fin 8, i.val < j.val →
      (rCert i i).a * (rCert j j).a > 49 * ZOmega.normSq (rCert i j)) ∧
    (18472 * 3965 = 9236 * (305 * 26) ∧ 9236 > 2 * 3965) := by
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
