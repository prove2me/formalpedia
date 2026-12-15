-- Prove2me | Theorems.hex_16.hex_a0.Thm_WassermanFaust_degreeCentralization_eq_one_iff
-- name    : WassermanFaust.degreeCentralization_eq_one_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:31.590897+00:00
-- url     : https://prove2.me/theorems/16a07133-81c5-56ec-ab4c-1193acfe71f6
-- title:
--   C_D = 1 exactly for the star
-- statement:
--   **`C_D = 1` exactly for the star** (for `g ≥ 3`).
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Centralization.lean#L147-L161

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.degreeCentralization_eq_one_iff (hg : 3 ≤ Fintype.card V) :
    degreeCentralization G = 1 ↔ ∃ r, G = starGraph r := by sorry
