-- Prove2me | Theorems.hex_1a.hex_d1.Thm_Prove2MeDistanceGraphGap7_complete_density
-- name    : Prove2MeDistanceGraphGap7.complete_density
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:25:17.810697+00:00
-- url     : https://prove2.me/theorems/1ad11dec-3840-52c8-b0c0-3a5b5d38eadb
-- title:
--   Exact independence and circle values over the full family
-- statement:
--   For every positive integer k, the maximal upper density avoiding differences 1, k and k+7 equals the stated table, and so does the optimal circle value with those three labels. [Original source](https://arxiv.org/pdf/1401.7183#page=34) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/distance-graph-densities/CLASSIFICATION.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/distance-graph-densities/LEAN.md)
-- source:
--   Carraher, Galvin, Hartke, Radcliffe and Stolee, Conjecture 39 in the arXiv preprint, https://arxiv.org/pdf/1401.7183#page=34

import Definitions.hex_8e.hex_dd.Def_Prove2MeDistanceGraphGap7

open Prove2MeDistanceGraphGap7

open scoped BigOperators

theorem Prove2MeDistanceGraphGap7.complete_density (k : ℕ) (_hk : 1 ≤ k) :
    packing k 7 = densityFormula k ∧ circle k 7 = densityFormula k := by sorry
