-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.sharp_bound_seven
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:25.453431+00:00
-- url     : https://prove2.me/submissions/9de8cf9e-ec23-4163-ae33-e55c8b1fc0c9

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 3) 7 := ![[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0], [1, 2, 0],
      [2, 0, 1]]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = 3/7 ∧ srb R Finset.univ 1 = 3/7 ∧
      ((7 : ℚ) - 1) / (2 * 7) = 3/7 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


