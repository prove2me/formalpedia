-- Prove2me | solution 1 for BkmEntropicCurvature.thm18_gp0_det_strict_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:21:27.808575+00:00
-- url     : https://prove2.me/submissions/2567e951-01a7-44c0-8eec-4f8d782a52d6

import Theorems.hex_e8.hex_1d.Thm_BkmEntropicCurvature_sq_nonneg

open BkmEntropicCurvature

theorem solution (h Om rm : Int)
    (hOm : Om ≠ 0) (hrm1 : rm > 1) (hbound : 2 * Om * Om * rm < h * h + 2 * Om * Om) :
    16 * Om * Om * (rm - 1) * (rm + 1)
      * (h * h + 2 * Om * Om - 2 * Om * Om * rm)
      * (h * h + 2 * Om * Om + 2 * Om * Om * rm) > 0 := by
  have hOm2 : Om * Om > 0 := by
    by_cases hp : Om > 0
    · exact Int.mul_pos hp hp
    · have hn : -Om > 0 := by omega
      have hsq : (-Om) * (-Om) > 0 := Int.mul_pos hn hn
      have heq : (-Om) * (-Om) = Om * Om := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [heq] at hsq; exact hsq
  have f1 : 16 * Om * Om > 0 := by
    have : 16 * Om * Om = 16 * (Om * Om) := by grind
    omega
  have f2 : rm - 1 > 0 := by omega
  have f3 : rm + 1 > 0 := by omega
  have f4 : h * h + 2 * Om * Om - 2 * Om * Om * rm > 0 := by omega
  have h2Om2 : 2 * Om * Om > 0 := by
    have : 2 * Om * Om = 2 * (Om * Om) := by grind
    omega
  have h2Om2rm : 2 * Om * Om * rm > 0 := Int.mul_pos h2Om2 (by omega)
  have hh2 : 0 <= h * h := sq_nonneg h
  have f5 : h * h + 2 * Om * Om + 2 * Om * Om * rm > 0 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos f1 f2) f3) f4) f5
