-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.laplacePairConstants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:17:54.127523+00:00
-- url     : https://prove2.me/submissions/8f19840a-cc83-4566-8243-ad9c706e3920

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
set_option autoImplicit false

theorem solution : Real.exp (1-(16:ℝ)) < 1/4096 := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1:ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 15
  have he : (Real.exp (1:ℝ))^15 = Real.exp 15 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he] at hp
  have ht : (4096:ℝ) < Real.exp 15 := by norm_num at hp ⊢; linarith
  rw [show (1:ℝ)-16 = -(15:ℝ) by norm_num,Real.exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) ht
