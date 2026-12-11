-- Prove2me | solution 1 for FeldmanNissan2026.alpha_beta_constants
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:56:26.59571+00:00
-- url     : https://prove2.me/submissions/4ea48d46-bd5a-4daf-aae3-84441577bf64

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

open FeldmanNissan2026

theorem solution :
    0 < βPrime ∧ βPrime ≤ 1 ∧ 5 * βPrime * (4 + βPrime) = 12 * (1 + βPrime) ∧
      5 * βPrime / (3 * (1 + βPrime)) = αStar ∧ 4 / (4 + βPrime) = αStar := by
  have hs : Real.sqrt 19 * Real.sqrt 19 = 19 := Real.mul_self_sqrt (by norm_num)
  have hs4 : 4 < Real.sqrt 19 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs5 : Real.sqrt 19 < 9 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold βPrime αStar
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · linear_combination (4 / 5 : ℝ) * hs
  · have hne : (3 * (1 + (2 * Real.sqrt 19 - 4) / 5)) ≠ 0 := ne_of_gt (by linarith)
    rw [div_eq_iff hne]
    linear_combination (4 / 15 : ℝ) * hs
  · have hne : (4 + (2 * Real.sqrt 19 - 4) / 5) ≠ 0 := ne_of_gt (by linarith)
    rw [div_eq_iff hne]
    linear_combination (4 / 45 : ℝ) * hs
