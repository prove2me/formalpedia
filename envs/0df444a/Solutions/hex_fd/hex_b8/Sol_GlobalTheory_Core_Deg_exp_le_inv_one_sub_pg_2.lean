-- Prove2me | solution 2 for GlobalTheory.Core.Deg.exp_le_inv_one_sub_pg
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:30:24.404199+00:00
-- url     : https://prove2.me/submissions/410d28b1-2434-4add-b0f9-d60573c7ea80

import Mathlib

set_option autoImplicit false
noncomputable section

theorem solution (x : ℝ) (hx1 : x < 1) : Real.exp x * (1 - x) ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    _ = 1 := h2
