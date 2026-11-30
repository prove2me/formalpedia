-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_arity_six_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:54:03.215252+00:00
-- url     : https://prove2.me/submissions/a986bb64-0340-4c63-ac56-cbe1efd4e883

import Theorems.hex_4a.hex_88.Thm_FullHolant_Supplement_lemma_F_6_26
import Theorems.hex_71.hex_ae.Thm_FullHolant_Supplement_lemma_F_6_27_arity_six_det

set_option autoImplicit false

open FullHolant.Supplement

theorem solution {n : ℕ} (N : ℕ) (hN : Odd N) (hN3 : 3 ≤ N) (F : (Fin n → Bool) → ℂ)
    (L R : Fin 3 → Fin n) (h : (Fin 3 → Bool) → ℂ)
    (hE : ∀ z, F z ≠ 0 → ∀ i, z (L i) = z (R i))
    (hF : ∀ z, (∀ i, z (L i) = z (R i)) → F z = h (fun i => z (L i)))
    (hnz : ∀ t, h t ≠ 0) (h0 : h (fun _ => false) = 1)
    (hrank : ∀ i j : Fin 3, i ≠ j → ∃ (v₀ : Bool → ℂ) (v : Fin 3 → Bool → ℂ),
      ∀ t : Fin 3 → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k))
    (hdet : ∀ s : ℂ, s ^ N = 1 →
      (h ![false, false, false] - s * h ![true, false, false]) *
          (h ![false, true, true] - s * h ![true, true, true]) -
        (h ![false, false, true] - s * h ![true, false, true]) *
          (h ![false, true, false] - s * h ![true, true, false]) = 0) :
    ∃ ρ : Fin 3 → ℂ, (∀ i, ρ i ≠ 0) ∧
      ∀ z : Fin n → Bool, F z =
        ∏ i, (if z (L i) = z (R i) then (if z (L i) then ρ i else 1) else 0) := by
  obtain ⟨ρ, κ, hρ, _hκ, h1, h2, h3⟩ := (lemma_F_6_26 3 le_rfl h hnz h0 hrank).2 rfl
  -- the eight values of `h` in the form (F.29)
  have e100 : (![true, false, false] : Fin 3 → Bool) = fun k => decide (k = 0) := by
    funext k; fin_cases k <;> rfl
  have e010 : (![false, true, false] : Fin 3 → Bool) = fun k => decide (k = 1) := by
    funext k; fin_cases k <;> rfl
  have e001 : (![false, false, true] : Fin 3 → Bool) = fun k => decide (k = 2) := by
    funext k; fin_cases k <;> rfl
  have e110 : (![true, true, false] : Fin 3 → Bool) = fun k => decide (k = 0 ∨ k = 1) := by
    funext k; fin_cases k <;> rfl
  have e101 : (![true, false, true] : Fin 3 → Bool) = fun k => decide (k = 0 ∨ k = 2) := by
    funext k; fin_cases k <;> rfl
  have e011 : (![false, true, true] : Fin 3 → Bool) = fun k => decide (k = 1 ∨ k = 2) := by
    funext k; fin_cases k <;> rfl
  have e000 : (![false, false, false] : Fin 3 → Bool) = fun _ => false := by
    funext k; fin_cases k <;> rfl
  have e111 : (![true, true, true] : Fin 3 → Bool) = fun _ => true := by
    funext k; fin_cases k <;> rfl
  have v000 : h ![false, false, false] = 1 := by rw [e000]; exact h0
  have v100 : h ![true, false, false] = ρ 0 := by rw [e100]; exact h1 0
  have v010 : h ![false, true, false] = ρ 1 := by rw [e010]; exact h1 1
  have v001 : h ![false, false, true] = ρ 2 := by rw [e001]; exact h1 2
  have v110 : h ![true, true, false] = κ * ρ 0 * ρ 1 := by rw [e110]; exact h2 0 1 (by decide)
  have v101 : h ![true, false, true] = κ * ρ 0 * ρ 2 := by rw [e101]; exact h2 0 2 (by decide)
  have v011 : h ![false, true, true] = κ * ρ 1 * ρ 2 := by rw [e011]; exact h2 1 2 (by decide)
  have v111 : h ![true, true, true] = κ * (ρ 0 * ρ 1 * ρ 2) := by
    rw [e111, h3, Fin.prod_univ_three]
  -- κ = 1 from the singular closures
  have hD := lemma_F_6_27_arity_six_det (ρ 0) (ρ 1) (ρ 2) κ
  dsimp only at hD
  obtain ⟨_, _, _, _, hk⟩ := hD
  have hκ1 : κ = 1 := by
    apply hk N hN hN3 (hρ 0) (hρ 1) (hρ 2)
    intro s hs
    have := hdet s hs
    rw [v000, v100, v010, v001, v110, v101, v011, v111] at this
    rw [Matrix.det_fin_two_of]
    simp only [Bool.false_eq_true, if_false, if_true]
    norm_num
    linear_combination this
  -- hence `h` is a product
  have hprod : ∀ t : Fin 3 → Bool, h t = ∏ i, if t i then ρ i else 1 := by
    intro t
    have ht : t = ![t 0, t 1, t 2] := by funext k; fin_cases k <;> rfl
    rw [ht, Fin.prod_univ_three]
    rcases t 0 <;> rcases t 1 <;> rcases t 2 <;>
      simp [v000, v100, v010, v001, v110, v101, v011, v111, hκ1]
  refine ⟨ρ, hρ, fun z => ?_⟩
  by_cases hz : ∀ i, z (L i) = z (R i)
  · rw [hF z hz, hprod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [if_pos (hz i)]
  · push_neg at hz
    obtain ⟨i, hi⟩ := hz
    have hFz : F z = 0 := by
      by_contra hne
      exact hi (hE z hne i)
    rw [hFz]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
