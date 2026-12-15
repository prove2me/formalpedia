-- Prove2me | Theorems.hex_21.hex_4e.Thm_WassermanFaust_SignedGraph_isBalanced_iff_exists_bipartition
-- name    : WassermanFaust.SignedGraph.isBalanced_iff_exists_bipartition
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:34.597705+00:00
-- url     : https://prove2.me/theorems/214eb35b-8779-51a1-980a-b00ecc1e3da3
-- title:
--   The structure theorem
-- statement:
--   **The structure theorem** (Cartwright and Harary 1956; Wasserman–Faust, Chapter 6). A signed graph is balanced if and only if its nodes can be partitioned into two subsets, `A` and its complement (either may be empty), such that every positive line joins two nodes of the same subset and every negative line joins nodes of different subsets.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L172-L202

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.isBalanced_iff_exists_bipartition :
    S.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)) := by sorry
