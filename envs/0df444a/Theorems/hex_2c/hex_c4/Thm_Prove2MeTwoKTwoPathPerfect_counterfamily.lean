-- Prove2me | Theorems.hex_2c.hex_c4.Thm_Prove2MeTwoKTwoPathPerfect_counterfamily
-- name    : Prove2MeTwoKTwoPathPerfect.counterfamily
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:14.822416+00:00
-- url     : https://prove2.me/theorems/2cc4d8f9-f874-5f5d-92a0-14f3222b62b9
-- title:
--   Unbounded-order counterexamples with both forbidden induced graphs
-- statement:
--   For every natural order bound there is a graph of at least that order containing neither induced 2K₂ nor an induced five-vertex path, and whose chromatic number exceeds its path span by exactly one. [Original source](https://arxiv.org/html/2506.19100v1#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-twok2-free-path-perfect/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-twok2-free-path-perfect/REVIEW.md)
-- source:
--   Cameron and Clow, arXiv:2506.19100v1, 2K₂-free clause of Conjecture 7.3 and Conjecture 7.4, https://arxiv.org/html/2506.19100v1#S7

import Definitions.hex_a8.hex_28.Def_Prove2MeTwoKTwoPathPerfect

open Prove2MeTwoKTwoPathPerfect

open scoped BigOperators

theorem Prove2MeTwoKTwoPathPerfect.counterfamily (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
      (¬ Induces G twoEdges) ∧ (¬ Induces G fivePath) ∧
        G.chromaticNumber = pathSpan G + 1 := by sorry
