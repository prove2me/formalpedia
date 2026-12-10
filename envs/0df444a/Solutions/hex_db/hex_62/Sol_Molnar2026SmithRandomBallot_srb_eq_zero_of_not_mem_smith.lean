-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.srb_eq_zero_of_not_mem_smith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:16:45.791995+00:00
-- url     : https://prove2.me/submissions/1fbb2201-78b4-4092-86f4-223ec2bfe511

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution {n : ℕ} (R : Profile α n) (A : Finset α) {x : α}
    (hx : x ∉ smith R A) : srb R A x = 0 := by
  have h0 : topCount R (smith R A) x = 0 := by
    unfold topCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    unfold top at h
    have h2 := List.find?_some h
    simp at h2
    exact hx h2
  simp [srb, h0]
