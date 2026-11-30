-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_22_restored_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:24.608292+00:00
-- url     : https://prove2.me/submissions/c3c1e478-87be-489b-9f76-7fc4566177b9

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) (T : Bool → Bool → Bool → Bool → ℂ) (ξ e₁ e₂ : Bool) (a b c d : ℂ)
    (hsupp : ∀ p q k l, (p ^^ q) ≠ ξ → T p q k l = 0)
    (hA : ∀ k l, T false ξ k l =
      a * (if k = e₁ ∧ l = e₂ then 1 else 0) + c * (if k = !e₁ ∧ l = !e₂ then 1 else 0))
    (hB : ∀ k l, T true (!ξ) k l =
      b * (if k = e₁ ∧ l = e₂ then 1 else 0) + d * (if k = !e₁ ∧ l = !e₂ then 1 else 0))
    (hAne : a ≠ 0 ∨ c ≠ 0) (hBne : b ≠ 0 ∨ d ≠ 0)
    (hR : ∃ α : ℂ, α ^ N = 1 ∧
      ((c = -α * a ∧ d = -α * b) ∨ (b = 0 ∧ c = 0 ∧ d = α * a) ∨ (a = 0 ∧ d = 0 ∧ c = α * b))) :
    (∃ (f g : Bool → Bool → ℂ) (α : ℂ), α ^ N = 1 ∧
      f false ξ ≠ 0 ∧ f true (!ξ) ≠ 0 ∧ (∀ p q, (p ^^ q) ≠ ξ → f p q = 0) ∧
      (∀ k l, g k l = (if k = e₁ ∧ l = e₂ then 1 else 0) - α * (if k = !e₁ ∧ l = !e₂ then 1 else 0)) ∧
      ∀ p q k l, T p q k l = f p q * g k l) ∨
    (∃ (p₀ k₀ l₀ : Bool) (lam mu : ℂ), lam ≠ 0 ∧ mu ≠ 0 ∧ ∀ p q k l, T p q k l =
      lam * (if p = p₀ ∧ q = (p₀ ^^ ξ) ∧ k = k₀ ∧ l = l₀ then 1 else 0) +
        mu * (if p = !p₀ ∧ q = !(p₀ ^^ ξ) ∧ k = !k₀ ∧ l = !l₀ then 1 else 0)) := by
  obtain ⟨α, hα, h⟩ := hR
  -- reduce T to its two slices
  have hT : ∀ p q k l, T p q k l = if (p ^^ q) = ξ then (if p then T true (!ξ) k l else T false ξ k l)
      else 0 := by
    intro p q k l
    by_cases hpq : (p ^^ q) = ξ
    · rw [if_pos hpq]
      have hq : q = (p ^^ ξ) := by rw [← hpq]; cases p <;> cases q <;> rfl
      subst hq
      cases p <;> simp
    · rw [if_neg hpq, hsupp p q k l hpq]
  rcases h with ⟨hc, hd⟩ | ⟨hb, hc, hd⟩ | ⟨ha, hd, hc⟩
  · -- proportional alternative: a binary block on {i, j}
    left
    have ha : a ≠ 0 := by
      rcases hAne with h | h
      · exact h
      · intro h0; apply h; rw [hc, h0, mul_zero]
    have hb : b ≠ 0 := by
      rcases hBne with h | h
      · exact h
      · intro h0; apply h; rw [hd, h0, mul_zero]
    refine ⟨fun p q => if (p ^^ q) = ξ then (if p then b else a) else 0,
      fun k l => (if k = e₁ ∧ l = e₂ then 1 else 0) - α * (if k = !e₁ ∧ l = !e₂ then 1 else 0),
      α, hα, ?_, ?_, ?_, fun k l => rfl, ?_⟩
    · simp [ha]
    · simp [hb]
    · intro p q hpq; simp [hpq]
    · intro p q k l
      rw [hT, hA, hB, hc, hd]
      cases p <;> cases q <;> cases ξ <;> simp <;> split_ifs <;> ring
  · -- diagonal monomial: a quaternary CP block
    right
    have ha : a ≠ 0 := by
      rcases hAne with h | h
      · exact h
      · exact absurd hc h
    have hd0 : d ≠ 0 := by
      rcases hBne with h | h
      · exact absurd hb h
      · exact h
    refine ⟨false, e₁, e₂, a, α * a, ha, hd ▸ hd0, ?_⟩
    intro p q k l
    rw [hT, hA, hB, hb, hc, hd]
    cases p <;> cases q <;> cases ξ <;> simp
  · -- anti-diagonal monomial: a quaternary CP block
    right
    have hb : b ≠ 0 := by
      rcases hBne with h | h
      · exact h
      · exact absurd hd h
    have hc0 : c ≠ 0 := by
      rcases hAne with h | h
      · exact absurd ha h
      · exact h
    refine ⟨true, e₁, e₂, b, α * b, hb, hc ▸ hc0, ?_⟩
    intro p q k l
    rw [hT, hA, hB, ha, hc, hd]
    cases p <;> cases q <;> cases ξ <;> simp
