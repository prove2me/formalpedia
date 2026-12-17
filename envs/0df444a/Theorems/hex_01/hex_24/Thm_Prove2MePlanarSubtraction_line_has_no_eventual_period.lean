-- Prove2me | Theorems.hex_01.hex_24.Thm_Prove2MePlanarSubtraction_line_has_no_eventual_period
-- name    : Prove2MePlanarSubtraction.line_has_no_eventual_period
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:53:10.480382+00:00
-- url     : https://prove2.me/theorems/01245e3f-1f0f-5a40-8a75-0e8b78dc8386
-- title:
--   The line defeats every proposed eventual period
-- statement:
--   For every threshold N and every positive shift s in the height coordinate, some height y≥N changes outcome when advanced by s along the line. [Original source](https://arxiv.org/html/2307.12458v4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/planar-subtraction-games/PROOF.md)
-- source:
--   Larsson, Saha and Yokoo, Definition 56 and Conjecture 57, and Gurvich and Vyalyi, Conjecture 2, https://arxiv.org/html/2307.12458v4

import Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

theorem Prove2MePlanarSubtraction.line_has_no_eventual_period (N s : ℕ) (_hs : 0 < s) :
    ∃ y : ℕ, N ≤ y ∧
      ((Wins (138*y+124) y ∧ ¬ Wins (138*(y+s)+124) (y+s)) ∨
       (¬ Wins (138*y+124) y ∧ Wins (138*(y+s)+124) (y+s))) := by sorry
