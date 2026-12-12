-- Prove2me | solution 1 for KSumFreeDilatesSharp.mem_revMapSub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:21:41.132795+00:00
-- url     : https://prove2.me/submissions/8eb171f1-95c2-4a7a-8f34-6fe63e2bf142

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_2f.hex_28.Thm_KSumFreeDilatesSharp_mem_append_iff

open KSumFreeDilatesSharp

theorem solution (twoS : Nat) (z : Nat) : ∀ (xs : List Nat),
    z ∈ revMapSub twoS xs ↔ ∃ b, b ∈ xs ∧ z = twoS - b
  | [] => ⟨fun h => (by cases h), fun ⟨_, hb, _⟩ => (by cases hb)⟩
  | x :: xs => by
    constructor
    · intro h
      cases (mem_append_iff z (revMapSub twoS xs) [twoS - x]).mp h with
      | inl hl =>
        match (solution twoS z xs).mp hl with
        | ⟨b, hb, heq⟩ => exact ⟨b, List.Mem.tail _ hb, heq⟩
      | inr hr =>
        cases hr with
        | head => exact ⟨x, List.Mem.head _, rfl⟩
        | tail _ h2 => cases h2
    · intro ⟨b, hb, heq⟩
      cases hb with
      | head =>
        apply (mem_append_iff z (revMapSub twoS xs) [twoS - x]).mpr
        exact Or.inr (heq ▸ List.Mem.head _)
      | tail _ htl =>
        apply (mem_append_iff z (revMapSub twoS xs) [twoS - x]).mpr
        exact Or.inl ((solution twoS z xs).mpr ⟨b, htl, heq⟩)
