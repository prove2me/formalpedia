-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_vote_margin_set_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:11:08.767149+00:00
-- url     : https://prove2.me/submissions/2cac43f4-0a59-437a-b08a-9152b759912b

import Mathlib

open Finset in
theorem solution {X H L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L]
    (m N : ℕ) (hN : 0 < N) (x : Fin m → X) (y : Fin m → L) (h : H → X → L → ℝ)
    (hh : ∀ η z l, h η z l = 0 ∨ h η z l = 1)
    (T : Finset (Fin m → L → ℝ)) (hT : ∀ η, (fun i l => h η (x i) l) ∈ T) :
    ∃ 𝒜 : Finset (Finset (Fin m)), 𝒜.card ≤ (N + 1) * T.card ^ N ∧
      ∀ (v : Fin N → H) (θ : ℝ), 0 < θ →
        univ.filter (fun i => θ / 2 < (1 / (N : ℝ)) * ∑ k, h (v k) (x i) (y i) -
          (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
            (fun l => (1 / (N : ℝ)) * ∑ k, h (v k) (x i) l)) ∈ 𝒜 := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set Φ : (Fin N → (Fin m → L → ℝ)) → Fin m → ℝ := fun τ i =>
    (1 / (N : ℝ)) * ∑ k, τ k i (y i) - (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
      (fun l => (1 / (N : ℝ)) * ∑ k, τ k i l) with hΦ
  refine ⟨((Fintype.piFinset fun _ : Fin N => T) ×ˢ range (N + 1)).image
    (fun p => univ.filter (fun i => ((p.2 : ℕ) : ℝ) + 1 ≤ N * Φ p.1 i)), ?_, ?_⟩
  · refine (card_image_le).trans ?_
    rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_range]
    rw [mul_comm]
  · intro v θ hθ
    set τ : Fin N → (Fin m → L → ℝ) := fun k i l => h (v k) (x i) l with hτ
    -- a sum of N zero-one values is a natural number at most N
    have natsum : ∀ f : Fin N → ℝ, (∀ k, f k = 0 ∨ f k = 1) →
        ∃ n : ℕ, ∑ k, f k = n ∧ n ≤ N := by
      intro f hf
      refine ⟨(univ.filter fun k => f k = 1).card, ?_, ?_⟩
      · rw [natCast_card_filter]
        refine sum_congr rfl fun k _ => ?_
        rcases hf k with e | e <;> simp [e]
      · exact (card_filter_le _ _).trans (by simp)
    -- integrality of N * margin
    have hint : ∀ i, ∃ z : ℤ, (N : ℝ) * Φ τ i = z ∧ (z : ℝ) ≤ N := by
      intro i
      obtain ⟨y', _, hsup⟩ := exists_mem_eq_sup' (univ_nontrivial.erase_nonempty (a := y i))
        (fun l => (1 / (N : ℝ)) * ∑ k, τ k i l)
      obtain ⟨n1, e1, hn1⟩ := natsum (fun k => τ k i (y i)) (fun k => hh _ _ _)
      obtain ⟨n2, e2, _⟩ := natsum (fun k => τ k i y') (fun k => hh _ _ _)
      refine ⟨(n1 : ℤ) - n2, ?_, ?_⟩
      · simp only [hΦ, hsup]
        rw [e1, e2]
        push_cast
        field_simp
      · push_cast
        have : (n1 : ℝ) ≤ N := by exact_mod_cast hn1
        have : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
        linarith
    set a := (N : ℝ) * θ / 2 with ha
    have ha0 : 0 ≤ a := by positivity
    refine mem_image.2 ⟨(τ, min ⌊a⌋₊ N), mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · exact Fintype.mem_piFinset.2 fun k => hT (v k)
    · exact mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
    · ext i
      simp only [mem_filter, mem_univ, true_and]
      change ((min ⌊a⌋₊ N : ℕ) : ℝ) + 1 ≤ N * Φ τ i ↔ θ / 2 < Φ τ i
      obtain ⟨z, hz, hzN⟩ := hint i
      rw [hz]
      have hlt : θ / 2 < Φ τ i ↔ a < z := by
        rw [← hz, ha]
        constructor
        · intro h1; nlinarith
        · intro h1; nlinarith
      rw [hlt]
      constructor
      · intro h1
        have hc : min ⌊a⌋₊ N < N := by
          have : ((min ⌊a⌋₊ N : ℕ) : ℝ) < N := by linarith
          exact_mod_cast this
        have hcf : min ⌊a⌋₊ N = ⌊a⌋₊ := by
          rcases le_total ⌊a⌋₊ N with h2 | h2
          · exact min_eq_left h2
          · rw [min_eq_right h2] at hc; exact absurd hc (lt_irrefl _)
        rw [hcf] at h1
        exact lt_of_lt_of_le (Nat.lt_floor_add_one a) h1
      · intro h1
        have h2 : ((⌊a⌋₊ : ℕ) : ℝ) < z := lt_of_le_of_lt (Nat.floor_le ha0) h1
        have h3 : ((⌊a⌋₊ : ℕ) : ℤ) < z := by exact_mod_cast h2
        have h4 : ((⌊a⌋₊ : ℕ) : ℤ) + 1 ≤ z := h3
        have h5 : (((⌊a⌋₊ : ℕ) : ℝ)) + 1 ≤ z := by exact_mod_cast h4
        have h6 : ((min ⌊a⌋₊ N : ℕ) : ℝ) ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast min_le_left _ _
        linarith
