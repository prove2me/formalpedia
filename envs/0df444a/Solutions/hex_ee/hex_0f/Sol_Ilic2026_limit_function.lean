-- Prove2me | solution 1 for Ilic2026.limit_function
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:20:58.654846+00:00
-- url     : https://prove2.me/submissions/4e4c95ad-ef48-4f4f-9604-4d4eaade396f

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

theorem solution :
    let g : ℝ → ℝ := fun c => (c ^ 2 + c + 1) / (2 * (c + 1) * (2 * c + 1))
    g 3 = 13 / 56 ∧ (∀ c : ℝ, 0 < c → (g c < 1 / 4 ↔ 1 < c)) ∧
    (∀ c : ℝ, 0 < c → Real.sqrt 3 - 3 / 2 ≤ g c) ∧ g (1 + Real.sqrt 3) = Real.sqrt 3 - 3 / 2 := by
  intro g
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h74 : 0 < 7 - 4 * Real.sqrt 3 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [g]
    norm_num
  · intro c hc
    have hpos : 0 < 2 * (c + 1) * (2 * c + 1) := by positivity
    simp only [g]
    rw [div_lt_iff₀ hpos]
    constructor <;> intro h <;> nlinarith
  · intro c hc
    have hpos : 0 < 2 * (c + 1) * (2 * c + 1) := by positivity
    simp only [g]
    rw [le_div_iff₀ hpos]
    have key : c ^ 2 + c + 1 - (Real.sqrt 3 - 3 / 2) * (2 * (c + 1) * (2 * c + 1))
        = (7 - 4 * Real.sqrt 3) * (c - (1 + Real.sqrt 3)) ^ 2 := by
      linear_combination (4 * Real.sqrt 3 + 1 - 8 * c) * hs
    have hnn : 0 ≤ (7 - 4 * Real.sqrt 3) * (c - (1 + Real.sqrt 3)) ^ 2 :=
      mul_nonneg h74.le (sq_nonneg _)
    linarith
  · simp only [g]
    have hpos : 0 < 2 * (1 + Real.sqrt 3 + 1) * (2 * (1 + Real.sqrt 3) + 1) := by positivity
    rw [div_eq_iff hpos.ne']
    linear_combination (-(4 * Real.sqrt 3 + 7)) * hs
