-- Prove2me | Theorems.hex_17.hex_b0.Thm_WassermanFaust_SignedGraph_triangle
-- name    : WassermanFaust.SignedGraph.triangle
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:44.810768+00:00
-- url     : https://prove2.me/theorems/17b0720f-3766-5c60-a450-afc7e834aefa
-- title:
--   In a complete signed graph, u → v → w → u is a cycle of length 3
-- statement:
--   In a complete signed graph, `u → v → w → u` is a cycle of length 3.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L297-L314

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.triangle {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hS : S.graph = ⊤) :
    ∃ c : S.graph.Walk u u, c.IsCycle ∧ c.length = 3 ∧
      (S.negCount c : ZMod 2) = S.sgn s(u, v) + S.sgn s(v, w) + S.sgn s(w, u) ∧
      S.negCount c = (if S.negative s(u, v) then 1 else 0) +
        (if S.negative s(v, w) then 1 else 0) + (if S.negative s(w, u) then 1 else 0) := by sorry
