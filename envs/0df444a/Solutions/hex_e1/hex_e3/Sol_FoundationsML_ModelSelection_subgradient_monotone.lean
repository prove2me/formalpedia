-- Prove2me | solution 1 for FoundationsML.ModelSelection.subgradient_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:52.382989+00:00
-- url     : https://prove2.me/submissions/bbe4c3ef-ff70-4fe6-8157-ea3be1b22fbc

import Mathlib

theorem solution (Φ : ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) (hu : u₁ < u₂)
    (hv₁ : ∀ w, Φ u₁ + v₁ * (w - u₁) ≤ Φ w) (hv₂ : ∀ w, Φ u₂ + v₂ * (w - u₂) ≤ Φ w) :
    v₁ ≤ v₂ := by
  have h1 := hv₁ u₂
  have h2 := hv₂ u₁
  have h3 : v₁ * (u₂ - u₁) ≤ v₂ * (u₂ - u₁) := by linarith
  exact le_of_mul_le_mul_right h3 (by linarith)
