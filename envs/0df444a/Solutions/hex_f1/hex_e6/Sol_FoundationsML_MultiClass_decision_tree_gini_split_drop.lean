-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_gini_split_drop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:39:50.234754+00:00
-- url     : https://prove2.me/submissions/b2301071-e586-4c6a-850b-fbc4ec1116d1

import Mathlib

theorem solution (q τ δ γ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hγ : 0 ≤ γ) (hc : γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ) :
    let G : ℝ → ℝ := fun x => 4 * x * (1 - x)
    G q - (1 - τ) * G (q - τ * δ) - τ * G (q + (1 - τ) * δ) = 4 * τ * (1 - τ) * δ ^ 2 ∧
      16 * γ ^ 2 * (q * (1 - q)) ^ 2 ≤
        G q - (1 - τ) * G (q - τ * δ) - τ * G (q + (1 - τ) * δ) := by
  intro G
  have hid : G q - (1 - τ) * G (q - τ * δ) - τ * G (q + (1 - τ) * δ) = 4 * τ * (1 - τ) * δ ^ 2 := by
    simp only [G]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
  have hA : 0 ≤ γ * (q * (1 - q)) := mul_nonneg hγ hqq
  set s := τ * (1 - τ) with hs
  have hs0 : 0 ≤ s := mul_nonneg hτ0 (by linarith)
  have hs4 : s ≤ 1 / 4 := by rw [hs]; nlinarith [sq_nonneg (τ - 1 / 2)]
  -- (γ q(1-q))^2 ≤ (s δ)^2
  have h1 : (γ * (q * (1 - q))) ^ 2 ≤ (s * δ) ^ 2 := pow_le_pow_left₀ hA hc 2
  -- 4 s δ^2 ≥ 16 (s δ)^2 since s ≤ 1/4
  have h2 : 16 * (s * δ) ^ 2 ≤ 4 * s * δ ^ 2 := by
    have : 16 * (s * δ) ^ 2 = (4 * s) * (4 * s * δ ^ 2) := by ring
    have h3 : 0 ≤ 4 * s * δ ^ 2 := by positivity
    nlinarith
  have e : 16 * γ ^ 2 * (q * (1 - q)) ^ 2 = 16 * (γ * (q * (1 - q))) ^ 2 := by ring
  have e2 : 4 * τ * (1 - τ) * δ ^ 2 = 4 * s * δ ^ 2 := by rw [hs]; ring
  rw [e, e2]; nlinarith
