-- Prove2me | Theorems.hex_39.hex_fc.Thm_Erdos128_not_denseOnHalves_of_isIndepSet
-- name    : Erdos128.not_denseOnHalves_of_isIndepSet
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:24.342507+00:00
-- url     : https://prove2.me/theorems/39fc93ce-2b3e-509f-8e18-f7ce7a81f742
-- title:
--   An independent set of at least ⌊n/2⌋ vertices is a half with no edges, so the graph is not dense on halves
-- statement:
--   An independent set of at least `⌊n/2⌋` vertices is a half with no edges, so the graph is not dense on halves.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Basic.lean#L65-L79

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.not_denseOnHalves_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) (hcard : 2 * s.ncard + 1 ≥ Fintype.card V) : ¬ DenseOnHalves G := by sorry
