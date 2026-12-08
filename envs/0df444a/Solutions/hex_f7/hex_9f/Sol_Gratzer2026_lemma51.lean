-- Prove2me | solution 1 for Gratzer2026.lemma51
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:19.535337+00:00
-- url     : https://prove2.me/submissions/bba20a7d-62ef-481f-b896-bcb6bdc660d7

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] (c : α) :
    (∃ T : Sublattice α, (T : Set α) = {c}ᶜ) ↔ ¬ JoinReducible c ∧ ¬ MeetReducible c := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have hu' : u ∈ (T : Set α) := by rw [hT]; exact hu.ne
      have hv' : v ∈ (T : Set α) := by rw [hT]; exact hv.ne
      have h : u ⊔ v ∈ (T : Set α) := T.supClosed hu' hv'
      rw [hT, huv] at h
      exact h (Set.mem_singleton c)
    · rintro ⟨u, v, hu, hv, huv⟩
      have hu' : u ∈ (T : Set α) := by rw [hT]; exact hu.ne'
      have hv' : v ∈ (T : Set α) := by rw [hT]; exact hv.ne'
      have h : u ⊓ v ∈ (T : Set α) := T.infClosed hu' hv'
      rw [hT, huv] at h
      exact h (Set.mem_singleton c)
  · rintro ⟨hj, hm⟩
    refine ⟨{ carrier := {c}ᶜ, supClosed' := ?_, infClosed' := ?_ }, rfl⟩
    · intro a ha b hb hab
      have hab' : a ⊔ b = c := hab
      apply hj
      refine ⟨a, b, lt_of_le_of_ne (by rw [← hab']; exact le_sup_left) ha,
        lt_of_le_of_ne (by rw [← hab']; exact le_sup_right) hb, hab'⟩
    · intro a ha b hb hab
      have hab' : a ⊓ b = c := hab
      apply hm
      refine ⟨a, b, lt_of_le_of_ne (by rw [← hab']; exact inf_le_left) (Ne.symm ha),
        lt_of_le_of_ne (by rw [← hab']; exact inf_le_right) (Ne.symm hb), hab'⟩


