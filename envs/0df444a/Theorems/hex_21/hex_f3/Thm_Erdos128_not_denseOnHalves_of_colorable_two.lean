-- Prove2me | Theorems.hex_21.hex_f3.Thm_Erdos128_not_denseOnHalves_of_colorable_two
-- name    : Erdos128.not_denseOnHalves_of_colorable_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:50.33814+00:00
-- url     : https://prove2.me/theorems/21f3a5c6-a62f-57ae-9572-fde558c632c6
-- title:
--   Bipartite graphs (more generally, 2-colourable graphs) are never dense on halves
-- statement:
--   Bipartite graphs (more generally, `2`-colourable graphs) are never dense on halves.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean#L202-L208

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.not_denseOnHalves_of_colorable_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : ¬ DenseOnHalves G := by sorry
