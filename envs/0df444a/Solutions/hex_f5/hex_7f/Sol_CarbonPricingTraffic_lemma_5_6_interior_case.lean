-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_interior_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:22:33.445198+00:00
-- url     : https://prove2.me/submissions/1b78ffea-1b0e-4d8f-a848-2d03f1e9279a

import Mathlib

theorem solution {X : Type} (WE : ℝ → Set X) (G : X → ℝ)
    (hmono : ∀ l₁ l₂ : ℝ, l₁ < l₂ → ∀ x₁ ∈ WE l₁, ∀ x₂ ∈ WE l₂, G x₂ ≤ G x₁)
    (B llo l l' : ℝ) (h1 : llo < l) (h2 : l < l') (y : X) (hy : y ∈ WE llo) (hyB : G y ≤ B)
    (x' : X) (hx' : x' ∈ WE l') (hx'B : B ≤ G x') (x : X) (hx : x ∈ WE l) :
    G x = B ∧ G x ≤ B ∧ l * (G x - B) = 0 := by
  have a := hmono llo l h1 y hy x hx
  have b := hmono l l' h2 x hx x' hx'
  have e : G x = B := le_antisymm (a.trans hyB) (hx'B.trans b)
  exact ⟨e, e.le, by rw [e, sub_self, mul_zero]⟩
