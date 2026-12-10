-- Prove2me | Theorems.hex_1f.hex_68.Thm_Molnar2026SmithRandomBallot_sharp_bound_five
-- name    : Molnar2026SmithRandomBallot.sharp_bound_five
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:52:22.530313+00:00
-- url     : https://prove2.me/theorems/1f68d17c-275b-55c0-ba07-de4f1e4b4fb7
-- title:
--   Corollary 5.5 (viii): sharpness at n = 5
-- statement:
--   With ballots a b c (twice), b c a (twice), c a b, the Smith set is {a, b, c} and a, b have probability 2/5 = (5 - 1)/(2 * 5).
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (viii), proof, r = 2

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem sharp_bound_five :
    let R : Profile (Fin 3) 5 := ![[0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0], [2, 0, 1]]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = 2/5 ∧ srb R Finset.univ 1 = 2/5 ∧
      ((5 : ℚ) - 1) / (2 * 5) = 2/5 := by sorry

end Molnar2026SmithRandomBallot
