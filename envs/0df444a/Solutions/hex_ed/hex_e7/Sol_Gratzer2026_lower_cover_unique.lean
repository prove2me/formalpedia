-- Prove2me | solution 1 for Gratzer2026.lower_cover_unique
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:09.391387+00:00
-- url     : https://prove2.me/submissions/4d683177-1a4a-4d98-a460-39a07a5276a1

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] {c a a' : α} (hT : ¬ JoinReducible c)
    (ha : a ⋖ c) (ha' : a' ⋖ c) : a = a' := by
  by_contra hne
  apply hT
  refine ⟨a, a', ha.lt, ha'.lt, ?_⟩
  have h1 : a ⊔ a' ≤ c := sup_le ha.le ha'.le
  rcases h1.lt_or_eq with h | h
  · exfalso
    have hlt : a < a ⊔ a' := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hbb : a' ≤ a := by rw [heq]; exact le_sup_right
      rcases hbb.lt_or_eq with h2 | h2
      · exact ha'.2 h2 ha.lt
      · exact hne h2.symm
    exact ha.2 hlt h
  · exact h


