-- Prove2me | Theorems.hex_42.hex_8b.Thm_Molnar2026SmithRandomBallot_example_B_binary_dominance
-- name    : Molnar2026SmithRandomBallot.example_B_binary_dominance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:52:48.283852+00:00
-- url     : https://prove2.me/theorems/428bf20b-9637-5df9-94a9-f719c6f27d4a
-- title:
--   Appendix B: independence example for binary dominance consistency
-- statement:
--   For ballots a x b c, x b c a, x c a b: x beats every opponent, a, b, c form a cycle, and the random ballot on the whole agenda gives a probability 1/3.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix B, independence of (A4)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_B_binary_dominance :
    let R : Profile (Fin 4) 3 := ![[1, 0, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    IsCondorcetWinner R Finset.univ 0 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 1 ∧
      randomBallot R Finset.univ 1 = 1/3 := by sorry

end Molnar2026SmithRandomBallot
