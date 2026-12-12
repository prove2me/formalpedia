-- Prove2me | solution 1 for IntervalOrderBalance.interval_pair_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:19:49.392016+00:00
-- url     : https://prove2.me/submissions/3936ba34-185c-4cf9-973d-a99d05c51c57

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (a b : Int × Int) :
    ivDom a b ∨ ivDom b a ∨ ivNest a b ∨ ivNest b a := by
  by_cases h1 : a.1 ≤ b.1
  · by_cases h2 : a.2 ≤ b.2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, Int.le_of_not_le h2⟩))
  · have h1' : b.1 ≤ a.1 := Int.le_of_not_le h1
    by_cases h2 : b.2 ≤ a.2
    · exact Or.inr (Or.inl ⟨h1', h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1', Int.le_of_not_le h2⟩))
