-- Prove2me | Theorems.hex_10.hex_53.Thm_Erdos128_Slab_exists_half_le_of_offCycle_le
-- name    : Erdos128.Slab.exists_half_le_of_offCycle_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:52.419154+00:00
-- url     : https://prove2.me/theorems/10538214-562e-5d61-a5e9-fba96a8bab3f
-- title:
--   Corollary
-- statement:
--   **Corollary.** If at most `3/100` of the weight lies outside the induced 5-cycle, there is a half with edge weight at most `1/50`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L438-L465

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.exists_half_le_of_offCycle_le (hG : G.CliqueFree 3) (hC : IsInducedC5 G c)
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hW : ∑ v ∈ univ.filter (· ∉ cyc c), x v ≤ 3 / 100) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by sorry
