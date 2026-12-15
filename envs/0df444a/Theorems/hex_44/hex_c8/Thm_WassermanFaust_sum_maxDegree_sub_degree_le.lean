-- Prove2me | Theorems.hex_44.hex_c8.Thm_WassermanFaust_sum_maxDegree_sub_degree_le
-- name    : WassermanFaust.sum_maxDegree_sub_degree_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:35.311537+00:00
-- url     : https://prove2.me/theorems/44c82a95-a3c2-589d-ad52-f1b42d73cfc3
-- title:
--   Freeman's bound
-- statement:
--   **Freeman's bound**: `∑ᵢ [d(n*) - d(nᵢ)] ≤ (g - 1)(g - 2)`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Centralization.lean#L51-L63

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.sum_maxDegree_sub_degree_le :
    degreeSpread G ≤ (Fintype.card V - 1) * (Fintype.card V - 2) := by sorry
