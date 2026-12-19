-- Prove2me | Theorems.hex_18.hex_89.Thm_SimpleGraph_colorable_of_maxDegree_le_of_cliqueFree
-- name    : SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:15.843646+00:00
-- url     : https://prove2.me/theorems/18891411-82c7-5579-8afa-b7c41e2559f3
-- title:
--   Brooks's theorem
-- statement:
--   Brooks's theorem: for $k \ge 3$, every finite simple graph with maximum degree at most $k$ and no $(k+1)$-clique is $k$-colourable.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L1272-L1278

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : G.maxDegree ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k := by sorry
