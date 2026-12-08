-- Prove2me | Theorems.hex_1c.hex_97.Thm_Prove2MeAlexanderssonGraphicalDist_explicit_witness
-- name    : Prove2MeAlexanderssonGraphicalDist.explicit_witness
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:25.102039+00:00
-- url     : https://prove2.me/theorems/1c974063-aeb4-5f76-9d76-9b59e45a965f
-- title:
--   The explicit 71-vertex graph is also a counterexample
-- statement:
--   The ordered graph on 71 vertices described in the source, with two hubs and an attached clique with independent adjacent vertices, has a nonreal graphical dist root. [Original source](https://github.com/PerAlexandersson/RealRooted/issues/2641) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-graphical-dist/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-graphical-dist/review.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-graphical-dist/FORMALIZATION.md)
-- source:
--   Per Alexandersson, graphical dist conjecture for acyclic orientations, https://github.com/PerAlexandersson/RealRooted/issues/2641

import Definitions.hex_1b.hex_5c.Def_Prove2MeAlexanderssonGraphicalDist

open Prove2MeAlexanderssonGraphicalDist

open scoped BigOperators

theorem Prove2MeAlexanderssonGraphicalDist.explicit_witness :
    ∃ z : ℂ, (distPolynomial witness).eval z=0 ∧ z.im ≠ 0 := by sorry
