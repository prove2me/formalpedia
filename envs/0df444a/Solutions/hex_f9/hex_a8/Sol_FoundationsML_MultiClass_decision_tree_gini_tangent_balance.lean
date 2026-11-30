-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_gini_tangent_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:34:32.171833+00:00
-- url     : https://prove2.me/submissions/0bab6ef8-d5bd-4789-9b0a-40eed2f77750

import Mathlib

theorem solution (γ q τ δ : ℝ) (hγ : γ ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ : δ = γ * q * (1 - q) / (τ * (1 - τ))) :
    (∀ Δ : ℝ, 4 * (q - Δ) * (1 - (q - Δ)) + Δ * (4 - 8 * (q - Δ)) = 4 * q * (1 - q) + 4 * Δ ^ 2) ∧
    (4 * (q - τ * δ) * (1 - (q - τ * δ)) + τ * δ * (4 - 8 * (q - τ * δ)) =
        4 * (q + (1 - τ) * δ) * (1 - (q + (1 - τ) * δ)) -
          (1 - τ) * δ * (4 - 8 * (q + (1 - τ) * δ)) ↔ τ = 1 / 2) := by
  refine ⟨fun Δ => by ring, ?_⟩
  have hδ0 : δ ≠ 0 := by
    rw [hδ]
    have h1 : (1 - q) ≠ 0 := by linarith
    have h2 : (1 - τ) ≠ 0 := by linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hγ hq0.ne') h1) (mul_ne_zero hτ0.ne' h2)
  have e1 : 4 * (q - τ * δ) * (1 - (q - τ * δ)) + τ * δ * (4 - 8 * (q - τ * δ)) =
      4 * q * (1 - q) + 4 * (τ * δ) ^ 2 := by ring
  have e2 : 4 * (q + (1 - τ) * δ) * (1 - (q + (1 - τ) * δ)) -
      (1 - τ) * δ * (4 - 8 * (q + (1 - τ) * δ)) = 4 * q * (1 - q) + 4 * ((1 - τ) * δ) ^ 2 := by ring
  rw [e1, e2]
  constructor
  · intro h
    have h3 : δ ^ 2 * ((1 - τ) - τ) = 0 := by nlinarith
    have hd2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ0
    have := (mul_eq_zero.1 h3).resolve_left hd2
    linarith
  · intro h
    rw [h]; ring
