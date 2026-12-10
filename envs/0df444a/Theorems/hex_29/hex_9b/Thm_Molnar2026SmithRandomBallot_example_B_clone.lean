-- Prove2me | Theorems.hex_29.hex_9b.Thm_Molnar2026SmithRandomBallot_example_B_clone
-- name    : Molnar2026SmithRandomBallot.example_B_clone
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:48.974319+00:00
-- url     : https://prove2.me/theorems/299b45b0-707d-501c-91c7-72a4ae6d09ec
-- title:
--   Appendix B: independence example for subordinate-clone contraction
-- statement:
--   Inserting d immediately below a on the cyclic ballots a b c, b c a, c a b makes d a subordinate clone of a, both profiles stay full-Smith, and the uniform lottery on the Smith set gives d probability 1/4.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix B, independence of (A8)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_B_clone :
    let R : Profile (Fin 4) 3 := ![[0, 3, 1, 2], [1, 2, 0, 3], [2, 0, 3, 1]]
    IsSubordinateClone R 0 3 ∧ IsFullSmith R Finset.univ ∧
      IsFullSmith (restrict R {0, 1, 2}) {0, 1, 2} ∧
      (1 : ℚ) / (smith R Finset.univ).card = 1/4 := by sorry

end Molnar2026SmithRandomBallot
