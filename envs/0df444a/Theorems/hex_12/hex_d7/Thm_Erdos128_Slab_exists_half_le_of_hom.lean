-- Prove2me | Theorems.hex_12.hex_d7.Thm_Erdos128_Slab_exists_half_le_of_hom
-- name    : Erdos128.Slab.exists_half_le_of_hom
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:13.99065+00:00
-- url     : https://prove2.me/theorems/12d7a755-228f-598b-9919-328f171ec51e
-- title:
--   Homomorphisms to C₅
-- statement:
--   **Homomorphisms to `C₅`** (weighted version). If every edge of `G` folds onto an edge of `C₅`, every weighting has a half with edge weight at most `1/50`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L190-L201

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_half_le_of_hom {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (hf : ∀ u v, G.Adj u v → cycAdj (f u) (f v)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by sorry
