-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_matching_product_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:57.066637+00:00
-- url     : https://prove2.me/submissions/352bc437-6dda-488d-a23e-141612f6188b

import Mathlib

set_option autoImplicit false

open Finset

theorem F9MU_supp {n : ℕ} (σ : Fin n → Fin n) (hσ : ∀ u, σ (σ u) = u) (hσ' : ∀ u, σ u ≠ u)
    (B : Fin n → Bool → Bool → ℂ) (hB0 : ∀ u α, B u α α = 0) (hB1 : ∀ u α, B u α (!α) ≠ 0)
    (x : Fin n → Bool) :
    (∏ u ∈ univ.filter (fun u => u < σ u), B u (x u) (x (σ u))) ≠ 0 ↔ ∀ u, x u ≠ x (σ u) := by
  constructor
  · intro h u
    have hall := Finset.prod_ne_zero_iff.mp h
    have key : ∀ v, v < σ v → x v ≠ x (σ v) := by
      intro v hv heq
      exact hall v (by simp [hv]) (by rw [heq]; exact hB0 _ _)
    rcases lt_trichotomy u (σ u) with h1 | h1 | h1
    · exact key u h1
    · exact absurd h1.symm (hσ' u)
    · have := key (σ u) (by rw [hσ]; exact h1)
      rw [hσ] at this
      exact fun e => this e.symm
  · intro h
    refine Finset.prod_ne_zero_iff.mpr fun u _ => ?_
    have hu := h u
    have : x (σ u) = !x u := by
      revert hu; cases x u <;> cases x (σ u) <;> simp
    rw [this]; exact hB1 _ _

theorem solution {n : ℕ} (σ τ : Fin n → Fin n)
    (hσ : ∀ u, σ (σ u) = u) (hσ' : ∀ u, σ u ≠ u) (hτ : ∀ u, τ (τ u) = u) (hτ' : ∀ u, τ u ≠ u)
    (B C : Fin n → Bool → Bool → ℂ)
    (hB0 : ∀ u α, B u α α = 0) (hB1 : ∀ u α, B u α (!α) ≠ 0)
    (hC0 : ∀ u α, C u α α = 0) (hC1 : ∀ u α, C u α (!α) ≠ 0) (c : ℂ)
    (hprop : ∀ x : Fin n → Bool,
      ∏ u ∈ univ.filter (fun u => u < σ u), B u (x u) (x (σ u)) =
        c * ∏ u ∈ univ.filter (fun u => u < τ u), C u (x u) (x (τ u))) :
    σ = τ ∧ c ≠ 0 ∧
      ∀ u, u < σ u → ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p q : Bool, B u p q = μ * C u p q := by
  classical
  -- a canonical supported string for σ
  set x0 : Fin n → Bool := fun v => decide (v < σ v) with hx0
  have hx0s : ∀ u, x0 u ≠ x0 (σ u) := by
    intro u
    simp only [hx0, hσ]
    rcases lt_trichotomy u (σ u) with h | h | h
    · simp [h, not_lt.mpr h.le]
    · exact absurd h.symm (hσ' u)
    · simp [h, not_lt.mpr h.le]
  have hF0 := (F9MU_supp σ hσ hσ' B hB0 hB1 x0).mpr hx0s
  have hc : c ≠ 0 := by
    intro h; apply hF0; rw [hprop, h, zero_mul]
  -- equal supports
  have hsupp : ∀ x : Fin n → Bool, (∀ u, x u ≠ x (σ u)) ↔ (∀ u, x u ≠ x (τ u)) := by
    intro x
    rw [← F9MU_supp σ hσ hσ' B hB0 hB1 x, ← F9MU_supp τ hτ hτ' C hC0 hC1 x, hprop]
    constructor
    · intro h h'; exact h (by rw [h', mul_zero])
    · intro h h'; exact h ((mul_eq_zero.mp h').resolve_left hc)
  have hστ : σ = τ := by
    funext u
    by_contra hne
    set w := τ u with hw
    have hwu : w ≠ u := hτ' u
    have hσw : σ w ≠ u := by
      intro h; apply hne; rw [← h, hσ]
    set x : Fin n → Bool := fun v =>
      if v = u ∨ v = w then true else if σ v = u ∨ σ v = w then false else decide (v < σ v) with hx
    have hxs : ∀ v, x v ≠ x (σ v) := by
      intro v
      by_cases h1 : v = u ∨ v = w
      · have h2 : ¬ (σ v = u ∨ σ v = w) := by
          rcases h1 with rfl | rfl
          · rintro (h | h)
            · exact hσ' _ h
            · exact hne h
          · rintro (h | h)
            · exact hσw h
            · exact hσ' _ h
        have h3 : σ (σ v) = u ∨ σ (σ v) = w := by rw [hσ]; exact h1
        simp only [hx, if_pos h1, if_neg h2, if_pos h3]
        simp
      · by_cases h2 : σ v = u ∨ σ v = w
        · simp only [hx, if_neg h1, if_pos h2]
          simp
        · have h3 : ¬ (σ (σ v) = u ∨ σ (σ v) = w) := by rw [hσ]; exact h1
          simp only [hx, if_neg h1, if_neg h2, if_neg h3, hσ]
          rcases lt_trichotomy v (σ v) with h | h | h
          · simp [h, not_lt.mpr h.le]
          · exact absurd h.symm (hσ' v)
          · simp [h, not_lt.mpr h.le]
    have := ((hsupp x).mp hxs) u
    apply this
    rw [← hw]
    simp [hx]
  subst hστ
  refine ⟨rfl, hc, ?_⟩
  intro u0 hu0
  -- vary only the pair (u0, σ u0)
  set y : Bool → Bool → (Fin n → Bool) := fun p q =>
    Function.update (Function.update x0 u0 p) (σ u0) q with hy
  have hσu0 : σ u0 ≠ u0 := hσ' u0
  have hy1 : ∀ p q, y p q u0 = p := by
    intro p q; simp [hy, Function.update_of_ne hσu0.symm]
  have hy2 : ∀ p q, y p q (σ u0) = q := by
    intro p q; simp [hy]
  have hyo : ∀ p q v, v ≠ u0 → v ≠ σ u0 → y p q v = x0 v := by
    intro p q v h1 h2; simp [hy, Function.update_of_ne h1, Function.update_of_ne h2]
  have hmem : u0 ∈ univ.filter (fun u => u < σ u) := by simp [hu0]
  have split : ∀ (D : Fin n → Bool → Bool → ℂ) (p q : Bool),
      ∏ u ∈ univ.filter (fun u => u < σ u), D u (y p q u) (y p q (σ u)) =
        D u0 p q * ∏ u ∈ (univ.filter (fun u => u < σ u)).erase u0, D u (x0 u) (x0 (σ u)) := by
    intro D p q
    rw [← Finset.mul_prod_erase _ _ hmem, hy1, hy2]
    congr 1
    apply Finset.prod_congr rfl
    intro u hu
    have hu' := Finset.mem_erase.mp hu
    have hlt : u < σ u := (Finset.mem_filter.mp hu'.2).2
    have a1 : u ≠ u0 := hu'.1
    have a2 : u ≠ σ u0 := by
      intro h; rw [h, hσ] at hlt; exact absurd (lt_trans hlt hu0) (lt_irrefl _)
    have a3 : σ u ≠ u0 := by
      intro h; rw [← h, hσ] at hu0; exact absurd (lt_trans hu0 hlt) (lt_irrefl _)
    have a4 : σ u ≠ σ u0 := by
      intro h; apply a1; rw [← hσ u, h, hσ]
    rw [hyo p q u a1 a2, hyo p q (σ u) a3 a4]
  set P := ∏ u ∈ (univ.filter (fun u => u < σ u)).erase u0, B u (x0 u) (x0 (σ u)) with hP
  set P' := ∏ u ∈ (univ.filter (fun u => u < σ u)).erase u0, C u (x0 u) (x0 (σ u)) with hP'
  have hrel : ∀ p q, B u0 p q * P = c * (C u0 p q * P') := by
    intro p q
    have := hprop (y p q)
    rwa [split B p q, split C p q] at this
  -- nonvanishing of P and P'
  have hx0y : y (x0 u0) (x0 (σ u0)) = x0 := by
    funext v
    by_cases h1 : v = u0
    · subst h1; exact hy1 _ _
    by_cases h2 : v = σ u0
    · subst h2; exact hy2 _ _
    exact hyo _ _ v h1 h2
  have hPne : P ≠ 0 := by
    intro h; apply hF0
    have := split B (x0 u0) (x0 (σ u0))
    rw [hx0y] at this
    rw [this, ← hP, h, mul_zero]
  have hP'ne : P' ≠ 0 := by
    have hG0 := (F9MU_supp σ hσ hσ' C hC0 hC1 x0).mpr hx0s
    intro h; apply hG0
    have := split C (x0 u0) (x0 (σ u0))
    rw [hx0y] at this
    rw [this, ← hP', h, mul_zero]
  refine ⟨c * P' / P, div_ne_zero (mul_ne_zero hc hP'ne) hPne, fun p q => ?_⟩
  have := hrel p q
  field_simp
  linear_combination this
