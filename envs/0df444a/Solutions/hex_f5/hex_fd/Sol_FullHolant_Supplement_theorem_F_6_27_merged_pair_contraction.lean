-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_merged_pair_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:40.183324+00:00
-- url     : https://prove2.me/submissions/6b80640f-d417-4eb6-b32d-3ca83de5947e

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (F : (Fin n → Bool) → ℂ) (a a' b b' : Fin n)
    (haa' : a ≠ a') (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    (hbb' : b ≠ b')
    (hE : ∀ z, F z ≠ 0 → z a = z a' ∧ z b = z b') :
    (∀ (s : ℂ) (x : Fin n → Bool),
      F (Function.update (Function.update x a false) b false) -
          s * F (Function.update (Function.update x a true) b true) =
        if x a' = x b' then
          (if x a' then -s else 1) * F (Function.update (Function.update x a (x a')) b (x a'))
        else 0) ∧
    (∀ s : ℂ,
      F (Function.update (Function.update (fun _ => false) a false) b false) -
          s * F (Function.update (Function.update (fun _ => false) a true) b true) =
        F (fun _ => false)) := by
  have hupd_a : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c a = c := by
    intro x c; rw [Function.update_of_ne hab, Function.update_self]
  have hupd_b : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c b = c := by
    intro x c; rw [Function.update_self]
  have hupd_a' : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c a' = x a' := by
    intro x c; rw [Function.update_of_ne ha'b, Function.update_of_ne (Ne.symm haa')]
  have hupd_b' : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c b' = x b' := by
    intro x c; rw [Function.update_of_ne (Ne.symm hbb'), Function.update_of_ne (Ne.symm hab')]
  -- a lift is supported only if its common bit equals both partners
  have kill : ∀ (x : Fin n → Bool) (c : Bool), (c ≠ x a' ∨ c ≠ x b') →
      F (Function.update (Function.update x a c) b c) = 0 := by
    intro x c hc
    by_contra h
    obtain ⟨h1, h2⟩ := hE _ h
    rw [hupd_a, hupd_a'] at h1
    rw [hupd_b, hupd_b'] at h2
    rcases hc with hc | hc
    · exact hc h1
    · exact hc h2
  have formula : ∀ (s : ℂ) (x : Fin n → Bool),
      F (Function.update (Function.update x a false) b false) -
          s * F (Function.update (Function.update x a true) b true) =
        if x a' = x b' then
          (if x a' then -s else 1) * F (Function.update (Function.update x a (x a')) b (x a'))
        else 0 := by
    intro s x
    by_cases he : x a' = x b'
    · rw [if_pos he]
      rcases hx : x a' with _ | _
      · rw [kill x true (Or.inl (by rw [hx]; decide))]; simp
      · rw [kill x false (Or.inl (by rw [hx]; decide))]; simp
    · rw [if_neg he]
      have k0 : F (Function.update (Function.update x a false) b false) = 0 := by
        apply kill
        by_cases h0 : x a' = false
        · right; intro h; exact he (h0.trans h)
        · left; intro h; exact h0 h.symm
      have k1 : F (Function.update (Function.update x a true) b true) = 0 := by
        apply kill
        by_cases h0 : x a' = true
        · right; intro h; exact he (h0.trans h)
        · left; intro h; exact h0 h.symm
      rw [k0, k1]; ring
  refine ⟨formula, ?_⟩
  intro s
  rw [formula, if_pos rfl]
  simp only [Bool.false_eq_true, if_false, one_mul]
  congr 1
  funext i
  by_cases hib : i = b
  · subst hib; simp
  · by_cases hia : i = a
    · subst hia; simp [Function.update_of_ne hab]
    · simp [Function.update_of_ne hib, Function.update_of_ne hia]
