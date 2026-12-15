-- Prove2me | Theorems.hex_1f.hex_b2.Thm_Erdos111Bridge_finite_edgeSet_induce
-- name    : Erdos111Bridge.finite_edgeSet_induce
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:36.625017+00:00
-- url     : https://prove2.me/theorems/1fb2fc62-49df-5381-b2b5-1306ed14758c
-- title:
--   The edges of the induced subgraph (⊤
-- statement:
--   The edges of the induced subgraph `(⊤ : G.Subgraph).induce S` with `S` finite form a finite set.
--
--   _Role:_ part of a Lean bridge showing that two Lean statements of Erdős Problem 111 (erdosproblems.com/111) are equivalent: the formal-conjectures statement (namespace FC) and the statement of Plasma AI's Lean proof (namespace Plasma, github.com/plasma-ai/erdos-111). The definitions are copied from both (Apache 2.0); Plasma's proof itself is not included. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem111/Erdos111/Bridge.lean#L157-L167

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.finite_edgeSet_induce (S : Set V) (hS : S.Finite) :
    ((⊤ : G.Subgraph).induce S).edgeSet.Finite := by sorry
