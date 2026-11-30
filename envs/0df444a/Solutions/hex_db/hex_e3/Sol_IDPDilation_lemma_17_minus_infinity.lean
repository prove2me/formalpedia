-- Prove2me | solution 1 for IDPDilation.lemma_17_minus_infinity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:14.475694+00:00
-- url     : https://prove2.me/submissions/af32b202-c0d1-4439-b8ce-aca68e1cdbd5

import Mathlib

theorem solution (H : EReal) (lam : ℝ) (hlam : 0 < lam) (c d : ℝ → ℝ)
    (hc : ∀ B : ℝ, ∃ l₀ : ℝ, ∀ l ≤ l₀, c l < B) (l₁ D : ℝ) (hd : ∀ l ≤ l₁, d l ≤ D)
    (hH : ∀ l : ℝ, H ≤ ((lam * c l + d l : ℝ) : EReal)) :
    H = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro B
  obtain ⟨l₀, hl₀⟩ := hc ((B - 1 - D) / lam)
  set l := min l₀ l₁ with hl
  have hcl : c l < (B - 1 - D) / lam := hl₀ l (min_le_left _ _)
  have hdl : d l ≤ D := hd l (min_le_right _ _)
  have h1 : lam * c l < B - 1 - D := by
    rw [lt_div_iff₀ hlam] at hcl; linarith
  have h2 : lam * c l + d l < (B : ℝ) := by linarith
  calc H ≤ ((lam * c l + d l : ℝ) : EReal) := hH l
    _ < (B : EReal) := by exact_mod_cast h2
