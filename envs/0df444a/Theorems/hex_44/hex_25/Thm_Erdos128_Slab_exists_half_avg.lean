-- Prove2me | Theorems.hex_44.hex_25.Thm_Erdos128_Slab_exists_half_avg
-- name    : Erdos128.Slab.exists_half_avg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:22.645206+00:00
-- url     : https://prove2.me/theorems/44250cd4-e8c7-509a-a8b4-de7582e02a84
-- title:
--   Averaging over the ten halves
-- statement:
--   **Averaging over the ten halves.**
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L268-L298

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_half_avg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (π : Fin 5 → V → Fin 5)
    (hF : Feasible π x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (∑ i, (1 / 2 - pairW (π i) x i) * pairW (π i) x i) / 10 + Bbar G π x := by sorry
