-- Prove2me | Theorems.hex_3d.hex_92.Thm_Erdos128_Slab_exists_good_target
-- name    : Erdos128.Slab.exists_good_target
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:43.730289+00:00
-- url     : https://prove2.me/theorems/3d9268bd-6de8-520d-ba8f-3959dc3849b9
-- title:
--   Averaging
-- statement:
--   **Averaging.** Some target `i` has `m i + m (i+2) ≥ (2 + ε)/5`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L295-L329

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.exists_good_target (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ i, (2 + eps G c x) / 5 ≤
      merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) := by sorry
