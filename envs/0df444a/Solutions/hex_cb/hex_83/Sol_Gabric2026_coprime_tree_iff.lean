-- Prove2me | solution 1 for Gabric2026.coprime_tree_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:59:01.542182+00:00
-- url     : https://prove2.me/submissions/dd0cf208-3c92-4f66-8515-ec0262acc301

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
namespace Gabric2026


theorem _root_.solution (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.Coprime a b ↔ ∃ p : List Bool, nodeOf p = (a, b) := by
  have key : ∀ p : List Bool, Nat.Coprime (nodeOf p).1 (nodeOf p).2 := by
    intro p
    induction p using List.reverseRecOn with
    | nil => simp [nodeOf]
    | append_singleton l c ih =>
      simp only [nodeOf, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      generalize List.foldl (fun v c => child c v) (1, 1) l = v at ih ⊢
      obtain ⟨x, y⟩ := v
      cases c
      · simp only [child]; exact Nat.coprime_self_add_right.mpr ih
      · simp only [child]; exact Nat.coprime_add_self_left.mpr ih
  constructor
  · intro hc
    have main : ∀ n, ∀ a b : ℕ, a + b = n → 0 < a → 0 < b → Nat.Coprime a b →
        ∃ p : List Bool, nodeOf p = (a, b) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b hn ha hb hc
        rcases lt_trichotomy a b with h | h | h
        · have hc' : Nat.Coprime a (b - a) := by
            have e : b = a + (b - a) := by omega
            rw [e] at hc; exact Nat.coprime_self_add_right.mp hc
          obtain ⟨p, hp⟩ := ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega) hc'
          refine ⟨p ++ [false], ?_⟩
          simp only [nodeOf, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp ⊢
          rw [hp]; simp only [child]; ext <;> simp <;> omega
        · subst h
          have : a = 1 := by simpa [Nat.Coprime] using hc
          subst this
          exact ⟨[], by simp [nodeOf]⟩
        · have hc' : Nat.Coprime (a - b) b := by
            have e : a = (a - b) + b := by omega
            rw [e] at hc; exact Nat.coprime_add_self_left.mp hc
          obtain ⟨p, hp⟩ := ih ((a - b) + b) (by omega) (a - b) b rfl (by omega) hb hc'
          refine ⟨p ++ [true], ?_⟩
          simp only [nodeOf, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp ⊢
          rw [hp]; simp only [child]; ext <;> simp <;> omega
    exact main _ a b rfl ha hb hc
  · rintro ⟨p, hp⟩
    have := key p
    rw [hp] at this
    exact this

end Gabric2026

