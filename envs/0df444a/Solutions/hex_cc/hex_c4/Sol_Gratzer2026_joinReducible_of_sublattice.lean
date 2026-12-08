-- Prove2me | solution 1 for Gratzer2026.joinReducible_of_sublattice
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:14.211899+00:00
-- url     : https://prove2.me/submissions/ad12454b-779b-4487-8377-756c2f5fa5c8

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] {S : Sublattice α} {x : S}
    (h : JoinReducible x) : JoinReducible (x : α) := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  refine ⟨u, v, hu, hv, ?_⟩
  rw [← huv]; rfl


