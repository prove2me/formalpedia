-- Prove2me | solution 1 for FoundationsML.ModelSelection.bayes_score_indicator_diff_eq_abs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:17:01.507121+00:00
-- url     : https://prove2.me/submissions/133bb207-f54c-4978-9355-20000a0376ad

import Mathlib

theorem solution (u b : ℝ) :
    b * ((if u < 0 then (1 : ℝ) else 0) - (if b < 0 then (1 : ℝ) else 0)) =
      |b| * (if (u < 0 ∧ 0 ≤ b) ∨ (0 ≤ u ∧ b < 0) then (1 : ℝ) else 0) := by
  by_cases hu : u < 0 <;> by_cases hb : b < 0
  · rw [if_pos hu, if_pos hb, if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith)]; ring
  · rw [if_pos hu, if_neg hb, if_pos (Or.inl ⟨hu, not_lt.mp hb⟩), abs_of_nonneg (not_lt.mp hb)]
    ring
  · rw [if_neg hu, if_pos hb, if_pos (Or.inr ⟨not_lt.mp hu, hb⟩), abs_of_neg hb]; ring
  · rw [if_neg hu, if_neg hb, if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> contradiction)]; ring
