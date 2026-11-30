-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_8_2_alternating_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:33:42.433226+00:00
-- url     : https://prove2.me/submissions/a63f210c-0d7c-4ce7-b1e8-a4d2833e27e0

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (L : ℕ) (w : Fin L → Bool → Bool → ℂ) (hw : ∀ i α, w i α α = 0) (a b : Bool) :
    (∑ x : Fin (L + 1) → Bool,
        if x 0 = a ∧ x (Fin.last L) = b then ∏ i : Fin L, w i (x i.castSucc) (x i.succ) else 0) =
      if b = (a ^^ decide (L % 2 = 1)) then
        ∏ i : Fin L, w i (a ^^ decide (i.val % 2 = 1)) (!(a ^^ decide (i.val % 2 = 1)))
      else 0 := by
  have hpar : ∀ n : ℕ, decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  set xs : Fin (L + 1) → Bool := fun j => a ^^ decide (j.val % 2 = 1) with hxs
  rw [Finset.sum_eq_single xs]
  · have h0 : xs 0 = a := by simp [hxs]
    have hL : xs (Fin.last L) = (a ^^ decide (L % 2 = 1)) := by simp [hxs]
    rw [h0, hL]
    by_cases hb : b = (a ^^ decide (L % 2 = 1))
    · rw [if_pos ⟨rfl, hb.symm⟩, if_pos hb]
      apply Finset.prod_congr rfl
      intro i _
      simp only [hxs, Fin.val_castSucc, Fin.val_succ, hpar]
      cases a <;> simp
    · rw [if_neg (fun h => hb h.2.symm), if_neg hb]
  · intro x _ hx
    split_ifs with h
    · by_contra hne
      have hall := Finset.prod_ne_zero_iff.mp hne
      have hstep : ∀ i : Fin L, x i.succ = !x i.castSucc := by
        intro i
        have := hall i (mem_univ _)
        cases hc : x i.castSucc <;> cases hs : x i.succ <;> simp_all
      apply hx
      have key : ∀ n (hn : n < L + 1), x ⟨n, hn⟩ = xs ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero => intro hn; simpa [hxs] using h.1
        | succ n ih =>
          intro hn
          have h1 := hstep ⟨n, by omega⟩
          have e1 : (⟨n, by omega⟩ : Fin L).succ = ⟨n + 1, hn⟩ := rfl
          have e2 : (⟨n, by omega⟩ : Fin L).castSucc = ⟨n, by omega⟩ := rfl
          rw [e1, e2] at h1
          rw [h1, ih (by omega)]
          simp only [hxs, hpar]
          cases a <;> simp
      funext j
      exact key j.val j.isLt
    · rfl
  · intro h; exact absurd (mem_univ _) h
