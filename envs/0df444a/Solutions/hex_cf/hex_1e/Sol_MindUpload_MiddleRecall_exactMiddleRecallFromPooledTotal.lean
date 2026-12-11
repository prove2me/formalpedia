-- Prove2me | solution 1 for MindUpload.MiddleRecall.exactMiddleRecallFromPooledTotal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:42:48.579748+00:00
-- url     : https://prove2.me/submissions/a6d5be17-6795-4fb6-88df-dc39fdf3b638

import Mathlib.Tactic.Ring

theorem solution
    (l₁ u₁ l₂ u₂ l₃ u₃ K b : ℤ)
    (_h₁ : l₁ ≤ u₁) (_h₃ : l₃ ≤ u₃) :
    (∃ a c : ℤ, l₁ ≤ a ∧ a ≤ u₁ ∧ l₂ ≤ b ∧ b ≤ u₂ ∧
      l₃ ≤ c ∧ c ≤ u₃ ∧ c ≤ b ∧ b ≤ a ∧ a+b+c = K) ↔
    max (max l₂ l₃) (max (K-u₁-u₃) ((K-u₁+1)/2)) ≤ b ∧
      b ≤ min (min u₂ u₁) (min (K-l₁-l₃) ((K-l₃)/2)) := by
  constructor
  · rintro ⟨a, c, h⟩
    simp only [max_le_iff, le_min_iff]
    omega
  · intro h
    simp only [max_le_iff, le_min_iff] at h
    refine ⟨K - b - min (min u₃ b) (min (K-2*b) (K-b-l₁)), min (min u₃ b) (min (K-2*b) (K-b-l₁)), ?_⟩
    simp only [min_def]
    split_ifs <;> omega

