-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_25_no_isolated_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:20:50.815514+00:00
-- url     : https://prove2.me/submissions/111d574d-8160-41a8-962a-238373dd10f7

import Mathlib

set_option autoImplicit false

namespace FullHolantF625I

theorem e2_apply {n : ℕ} (p q k : Fin n) :
    Function.update (Function.update (fun _ : Fin n => false) p true) q true k = true ↔
      k = p ∨ k = q := by
  by_cases hq : k = q
  · subst hq; simp
  · by_cases hp : k = p
    · subst hp; simp [Function.update_of_ne hq]
    · simp [hp, hq]

theorem upd_false {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (hi : x i = false)
    (hj : x j = false) : Function.update (Function.update x i false) j false = x := by
  funext k
  by_cases hkj : k = j
  · subst hkj; rw [Function.update_self, hj]
  · by_cases hki : k = i
    · subst hki; rw [Function.update_of_ne hkj, Function.update_self, hi]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hki]

end FullHolantF625I

open FullHolantF625I in
theorem solution {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (u w : Fin n) (huw : u ≠ w) (hZ : ∀ x, f x ≠ 0 → x u ≠ x w)
    (hnz : ∀ k : Fin n, k ≠ u → k ≠ w →
      (∃ s ∈ Φ, ∃ x : Fin n → Bool,
        f (Function.update (Function.update x u false) k false) -
          s * f (Function.update (Function.update x u true) k true) ≠ 0) ∧
      (∃ s ∈ Φ, ∃ x : Fin n → Bool,
        f (Function.update (Function.update x w false) k false) -
          s * f (Function.update (Function.update x w true) k true) ≠ 0)) :
    False := by
  classical
  -- three variables outside `{u, w}`
  have hcard : 2 < (Finset.univ \ {u, w} : Finset (Fin n)).card := by
    have h2 : ({u, w} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {u, w}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨t, ht, k₁, hk₁, k₂, hk₂, htk₁, htk₂, hk₁₂⟩ := Finset.two_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at ht hk₁ hk₂
  have hF0 : f (fun _ => false) = 0 := by
    by_contra h; exact hZ _ h rfl
  -- Step A: `a_{uk} ≠ 0` for every `k ∉ {u, w}`
  have stepA : ∀ k : Fin n, k ≠ u → k ≠ w →
      f (Function.update (Function.update (fun _ : Fin n => false) u true) k true) ≠ 0 := by
    intro k hku hkw
    obtain ⟨⟨s, hs, hne⟩, -⟩ := hnz k hku hkw
    obtain ⟨σ, -, hσ⟩ := hmatch u k (Ne.symm hku)
    have h0 := (hσ s hs hne (fun _ => false)).mpr (fun _ _ _ => rfl)
    rw [upd_false _ u k rfl rfl, hF0, zero_sub] at h0
    intro hz; apply h0; rw [hz, mul_zero, neg_zero]
  -- Step B: the `(w, t)`-matching pairs `u` with every such `k`
  obtain ⟨⟨_, _, _⟩, ⟨s, hs, hne⟩⟩ := hnz t ht.1 ht.2
  obtain ⟨σ, hσfix, hσ⟩ := hmatch w t (Ne.symm ht.2)
  have hut : u ≠ t := fun h => ht.1 h.symm
  have pair : ∀ k : Fin n, k ≠ u → k ≠ w → k ≠ t → σ u = k := by
    intro k hku hkw hkt
    set x := Function.update (Function.update (fun _ : Fin n => false) u true) k true with hx
    have hxw : x w = false := by
      rw [← Bool.not_eq_true, hx, e2_apply]; rintro (h | h); exact huw h.symm; exact hkw h.symm
    have hxt : x t = false := by
      rw [← Bool.not_eq_true, hx, e2_apply]; rintro (h | h); exact hut h.symm; exact hkt h.symm
    have hxu : x u = true := (e2_apply u k u).mpr (Or.inl rfl)
    have hl1 : f (Function.update (Function.update x w true) t true) = 0 := by
      by_contra h
      apply hZ _ h
      rw [Function.update_of_ne hut, Function.update_of_ne huw, hxu,
        Function.update_of_ne (Ne.symm ht.2), Function.update_self]
    have hval : f (Function.update (Function.update x w false) t false) -
        s * f (Function.update (Function.update x w true) t true) ≠ 0 := by
      rw [upd_false x w t hxw hxt, hl1, mul_zero, sub_zero]
      exact stepA k hku hkw
    have hcos := (hσ s hs hne x).mp hval u huw hut
    rw [hxu, eq_comm, hx, e2_apply] at hcos
    rcases hcos with h | h
    · exact absurd h (hσfix u huw hut)
    · exact h
  have e1 := pair k₁ hk₁.1 hk₁.2 (Ne.symm htk₁)
  have e2 := pair k₂ hk₂.1 hk₂.2 (Ne.symm htk₂)
  exact hk₁₂ (e1.symm.trans e2)
