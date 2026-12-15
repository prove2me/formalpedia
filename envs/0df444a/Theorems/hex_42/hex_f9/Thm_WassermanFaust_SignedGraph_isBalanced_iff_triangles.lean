-- Prove2me | Theorems.hex_42.hex_f9.Thm_WassermanFaust_SignedGraph_isBalanced_iff_triangles
-- name    : WassermanFaust.SignedGraph.isBalanced_iff_triangles
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:45.212715+00:00
-- url     : https://prove2.me/theorems/42f97e58-a709-5c0c-abb6-19f53cf544b4
-- title:
--   Flament's theorem
-- statement:
--   **Flament's theorem** (1963; Wasserman–Faust p. 237). A complete signed graph is balanced if and only if every cycle of length 3 is positive.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L378-L416

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.isBalanced_iff_triangles (hS : S.graph = ⊤) :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 →
      S.IsPositive c := by sorry
