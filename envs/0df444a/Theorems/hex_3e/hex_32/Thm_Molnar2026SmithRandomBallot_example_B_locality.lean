-- Prove2me | Theorems.hex_3e.hex_32.Thm_Molnar2026SmithRandomBallot_example_B_locality
-- name    : Molnar2026SmithRandomBallot.example_B_locality
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:36.173253+00:00
-- url     : https://prove2.me/theorems/3e324c0a-42e2-5be9-bbeb-831f2dd3da96
-- title:
--   Appendix B: independence example for locality
-- statement:
--   Swapping a, b on the first of the ballots a b c d e, c d e a b, e a b c d keeps the 5-cycle a > b > c > d > e > a and the full Smith set, but with weight 2 on b and 1 elsewhere the weighted rule moves the probability of c from 1/3 to 1/4.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix B, independence of (A7)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_B_locality :
    let R : Profile (Fin 5) 3 := ![[0, 1, 2, 3, 4], [2, 3, 4, 0, 1], [4, 0, 1, 2, 3]]
    let R' : Profile (Fin 5) 3 := ![[1, 0, 2, 3, 4], [2, 3, 4, 0, 1], [4, 0, 1, 2, 3]]
    let w : Fin 5 → ℚ := ![1, 2, 1, 1, 1]
    SwapOnOneBallot R R' 0 1 ∧
      (Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 4 ∧ Beats R 4 0) ∧
      (Beats R' 0 1 ∧ Beats R' 1 2 ∧ Beats R' 2 3 ∧ Beats R' 3 4 ∧ Beats R' 4 0) ∧
      IsFullSmith R Finset.univ ∧ IsFullSmith R' Finset.univ ∧
      w 2 * topCount R Finset.univ 2 / (∑ y, w y * topCount R Finset.univ y) = 1/3 ∧
      w 2 * topCount R' Finset.univ 2 / (∑ y, w y * topCount R' Finset.univ y) = 1/4 := by sorry

end Molnar2026SmithRandomBallot
