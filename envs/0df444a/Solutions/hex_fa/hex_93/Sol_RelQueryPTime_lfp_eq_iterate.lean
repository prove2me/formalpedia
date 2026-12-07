-- Prove2me | solution 1 for RelQueryPTime.lfp_eq_iterate
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:35:40.264535+00:00
-- url     : https://prove2.me/submissions/640ac497-c611-407d-80c3-d13f772bf75e

import Mathlib
import Definitions.hex_d4.hex_06.Def_RelQueryPTime_Syntax

open RelQueryPTime

/-- Kleene iterates of a monotone operator on predicates over a finite type stabilise by step
`card α`. -/
lemma kleene_stable {α : Type} [Fintype α] (F : (α → Prop) → (α → Prop))
    (hF : ∀ S S' : α → Prop, (∀ t, S t → S' t) → ∀ u, F S u → F S' u) :
    F (F^[Fintype.card α] (fun _ => False)) = F^[Fintype.card α] (fun _ => False) := by
  classical
  set R : ℕ → α → Prop := fun k => F^[k] (fun _ => False) with hR
  have hsucc : ∀ k, R (k + 1) = F (R k) := fun k => Function.iterate_succ_apply' F k _
  have hle : ∀ k u, R k u → R (k + 1) u := by
    intro k
    induction k with
    | zero => intro u h; exact h.elim
    | succ k ih => intro u h; rw [hsucc] at h ⊢; exact hF _ _ ih u h
  let c : ℕ → ℕ := fun k => (Finset.univ.filter (R k)).card
  have hc : ∀ k, R (k + 1) ≠ R k → c k < c (k + 1) := by
    intro k hne
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu => by simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hle k u hu.2⟩, ?_⟩
    intro heq
    apply hne
    funext u
    have := congrArg (u ∈ ·) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.symm
  have key : ∀ k, R (k + 1) = R k ∨ k + 1 ≤ c (k + 1) := by
    intro k
    induction k with
    | zero =>
      by_cases h : R 1 = R 0
      · exact Or.inl h
      · right; have := hc 0 h; omega
    | succ k ih =>
      rcases ih with h | h
      · left; rw [hsucc (k + 1), h, ← hsucc]; exact h
      · by_cases h' : R (k + 2) = R (k + 1)
        · exact Or.inl h'
        · right; have := hc (k + 1) h'; omega
  have hcard : ∀ k, c k ≤ Fintype.card α := fun k => Finset.card_le_univ _
  rcases key (Fintype.card α) with h | h
  · rw [← hsucc]; exact h
  · have := hcard (Fintype.card α + 1); omega

theorem solution {σ : Schema} (j a : ℕ) (hd : Fin a → ℕ) (φ : Formula σ)
    (hmono : MonotoneIn j a φ) {n : ℕ} (B : Database σ n) (ρ : Env n) (Ξ : RelEnv n) :
    let F : ((Fin a → Fin n) → Prop) → ((Fin a → Fin n) → Prop) :=
      fun S u => φ.eval B (ρ.bind hd u) (Ξ.set j a S)
    F (F^[n ^ a] (fun _ => False)) = F^[n ^ a] (fun _ => False) ∧
    (∀ S : (Fin a → Fin n) → Prop, (∀ u, F S u → S u) →
      ∀ u, F^[n ^ a] (fun _ => False) u → S u) ∧
    ∀ vs : Fin a → ℕ, (Formula.lfp j a hd φ vs).eval B ρ Ξ ↔
      ∃ t, Matches ρ vs t ∧ F^[n ^ a] (fun _ => False) t := by
  intro F
  have hF : ∀ S S' : (Fin a → Fin n) → Prop, (∀ t, S t → S' t) → ∀ u, F S u → F S' u :=
    fun S S' h u hu => hmono n B (ρ.bind hd u) Ξ S S' h hu
  have hN : Fintype.card (Fin a → Fin n) = n ^ a := by simp
  have h1 : F (F^[n ^ a] (fun _ => False)) = F^[n ^ a] (fun _ => False) := by
    rw [← hN]; exact kleene_stable F hF
  have hbelow : ∀ S : (Fin a → Fin n) → Prop, (∀ u, F S u → S u) →
      ∀ k u, F^[k] (fun _ => False) u → S u := by
    intro S hS k
    induction k with
    | zero => intro u h; exact h.elim
    | succ k ih =>
      intro u h
      rw [Function.iterate_succ_apply'] at h
      exact hS u (hF _ _ ih u h)
  refine ⟨h1, fun S hS => hbelow S hS _, fun vs => ?_⟩
  constructor
  · rintro ⟨t, hm, ht⟩
    exact ⟨t, hm, ht _ (fun u hu => by rw [← h1]; exact hu)⟩
  · rintro ⟨t, hm, ht⟩
    exact ⟨t, hm, fun S hS => hbelow S hS _ t ht⟩
