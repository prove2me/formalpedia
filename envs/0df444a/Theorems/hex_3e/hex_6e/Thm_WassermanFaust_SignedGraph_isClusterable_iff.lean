-- Prove2me | Theorems.hex_3e.hex_6e.Thm_WassermanFaust_SignedGraph_isClusterable_iff
-- name    : WassermanFaust.SignedGraph.isClusterable_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:34.837353+00:00
-- url     : https://prove2.me/theorems/3e6e0fb3-f372-5604-adf1-dd2d9c449f78
-- title:
--   Davis's clusterability theorem
-- statement:
--   **Davis's clusterability theorem** (Davis 1967; Wasserman–Faust Theorem 6.1). A signed graph is clusterable if and only if it has no cycle containing exactly one negative line.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L226-L253

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.isClusterable_iff :
    S.IsClusterable ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by sorry
