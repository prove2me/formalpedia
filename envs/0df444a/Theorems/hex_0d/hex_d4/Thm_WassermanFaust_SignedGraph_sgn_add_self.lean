-- Prove2me | Theorems.hex_0d.hex_d4.Thm_WassermanFaust_SignedGraph_sgn_add_self
-- name    : WassermanFaust.SignedGraph.sgn_add_self
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:34.536169+00:00
-- url     : https://prove2.me/theorems/0dd491e0-ae56-592c-a22d-c3e6d2952955
-- title:
--   Signs add to zero in characteristic two
-- statement:
--   For a signed graph `S` and any line `e`, `S.sgn e + S.sgn e = 0` (signs take values in `ZMod 2`).
--
--   _Role:_ a basic lemma for the balance theorems of Wasserman and Faust, *Social Network Analysis* (1994), Chapter 6. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L95-L96

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.sgn_add_self (e : Sym2 V) : S.sgn e + S.sgn e = 0 := by sorry
