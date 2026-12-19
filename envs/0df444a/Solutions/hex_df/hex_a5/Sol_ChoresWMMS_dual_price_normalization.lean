-- Prove2me | solution 1 for ChoresWMMS.dual_price_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:06:33.172705+00:00
-- url     : https://prove2.me/submissions/43f4cf56-0948-45b9-a1a2-3751e95038d7

import Mathlib

open Finset

theorem solution {N M : Type} [Fintype N] [Fintype M] (E : N → M → Prop) (c : N → M → ℝ)
    (hc : ∀ i h, 0 ≤ c i h) (w : N → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hcrit : ∀ (lam : N → ℝ) (p : M → ℝ), (∀ i, 0 ≤ lam i) → (∀ h, 0 ≤ p h) →
      (∀ i h, E i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i)
    (lam : N → ℝ) (p : M → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hp : ∀ i h, E i h → p h ≤ lam i * c i h) (hW : ∑ i, lam i * w i ≤ 1) :
    (∀ i h, E i h → max (p h) 0 ≤ lam i * c i h) ∧ ∑ h, p h ≤ ∑ h, max (p h) 0 ∧
      ∑ h, p h ≤ β := by
  have h1 : ∀ i h, E i h → max (p h) 0 ≤ lam i * c i h :=
    fun i h hE => max_le (hp i h hE) (mul_nonneg (hlam i) (hc i h))
  have h2 : ∑ h, p h ≤ ∑ h, max (p h) 0 :=
    Finset.sum_le_sum (fun h _ => le_max_left _ _)
  refine ⟨h1, h2, ?_⟩
  have h3 := hcrit lam (fun h => max (p h) 0) hlam (fun h => le_max_right _ _) h1
  have h4 : β * ∑ i, lam i * w i ≤ β := by nlinarith
  linarith
