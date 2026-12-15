-- Prove2me | Theorems.hex_05.hex_aa.Thm_Erdos128_Slab_pos2_mem
-- name    : Erdos128.Slab.pos2_mem
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:10.1176+00:00
-- url     : https://prove2.me/theorems/05aa64a1-2e26-5f8f-bf40-125b46eb2e31
-- title:
--   The fold respects the cycle
-- statement:
--   The fold respects the cycle: every cycle-neighbour sits next to the chosen position.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L329-L330

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}

theorem Erdos128.Slab.pos2_mem : ∀ S : Finset (Fin 5), Indep S → ∀ i s, pos2 S i s ∈ cand S := by sorry
