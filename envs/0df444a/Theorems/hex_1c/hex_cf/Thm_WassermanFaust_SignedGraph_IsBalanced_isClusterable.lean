-- Prove2me | Theorems.hex_1c.hex_cf.Thm_WassermanFaust_SignedGraph_IsBalanced_isClusterable
-- name    : WassermanFaust.SignedGraph.IsBalanced.isClusterable
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:44.660531+00:00
-- url     : https://prove2.me/theorems/1ccfcaa7-4ed2-56ef-a849-b3564ed14de7
-- title:
--   A balanced signed graph is clusterable (with at most two clusters)
-- statement:
--   A balanced signed graph is clusterable (with at most two clusters).
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L255-L262

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.IsBalanced.isClusterable (hS : S.IsBalanced) : S.IsClusterable := by sorry
