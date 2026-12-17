-- Prove2me | Theorems.hex_41.hex_b8.Thm_Prove2MePlanarSubtraction_both_nonsemilinear
-- name    : Prove2MePlanarSubtraction.both_nonsemilinear
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:53:32.643672+00:00
-- url     : https://prove2.me/theorems/41b86d6f-9968-5d2e-96ea-b503de666a6e
-- title:
--   Both full outcome sets fail semilinearity
-- statement:
--   Neither the winning set in the nonnegative quadrant nor its complement is a finite union of translates of finitely generated additive submonoids. [Original source](https://arxiv.org/html/2307.12458v4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/planar-subtraction-games/PROOF.md)
-- source:
--   Larsson, Saha and Yokoo, Definition 56 and Conjecture 57, and Gurvich and Vyalyi, Conjecture 2, https://arxiv.org/html/2307.12458v4

import Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

theorem Prove2MePlanarSubtraction.both_nonsemilinear :
    ¬ Semilinear {p : ℕ×ℕ | Wins p.1 p.2} ∧
    ¬ Semilinear {p : ℕ×ℕ | ¬ Wins p.1 p.2} := by sorry
