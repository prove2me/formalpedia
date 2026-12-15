-- Prove2me | Theorems.hex_10.hex_81.Thm_Erdos128_Slab_outer_isInducedC5
-- name    : Erdos128.Slab.outer_isInducedC5
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:34.399439+00:00
-- url     : https://prove2.me/theorems/10818378-54d0-5444-b39f-b1e2b65811a8
-- title:
--   The outer cycle of the Grötzsch graph is an induced 5-cycle
-- statement:
--   The outer five vertices `outer` of the Grötzsch graph form an induced 5-cycle.
--
--   _Role:_ part of the Grötzsch-graph case study for Erdős Problem 128 (erdosproblems.com/128). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Grotzsch.lean#L54-L56

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.outer_isInducedC5 : IsInducedC5 grotzsch outer := by sorry
