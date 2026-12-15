-- Prove2me | Theorems.hex_04.hex_15.Thm_Erdos128_Slab_pullback_gen
-- name    : Erdos128.Slab.pullback_gen
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:10.184175+00:00
-- url     : https://prove2.me/theorems/0415194d-2276-5d6b-b31c-f7640aab4e13
-- title:
--   Pull-back along any fold
-- statement:
--   **Pull-back along any fold.** A half `z` of the folded weights gives a half of `G` whose edge weight exceeds `e5 z` by at most the bad edges inside the support of `z`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L88-L163

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.pullback_gen {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ mass f x j) (hzs : ∑ j, z j = 1 / 2)
    (used : Finset (Fin 5)) (hused : ∀ j, z j ≠ 0 → j ∈ used) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + badIn G f used x := by sorry
