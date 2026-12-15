-- Prove2me | Theorems.hex_32.hex_4e.Thm_Erdos128_Slab_grotzsch_Hstar
-- name    : Erdos128.Slab.grotzsch_Hstar
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:39.627566+00:00
-- url     : https://prove2.me/theorems/324ea94a-cb81-5664-bf42-14baf4380733
-- title:
--   The half H*
-- statement:
--   **The half `H*`** for D₅-symmetric weights near the balanced outer `C₅`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Grotzsch.lean#L78-L99

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.grotzsch_Hstar (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 5 * a + 5 * b + c = 1) (hc6 : c ≤ 1 / 6)
    (hreg : 2 * b + 3 * c / 25 ≤ 7 / 50) :
    ∃ y : Fin 11 → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ (![a, a, a, a, a, b, b, b, b, b, c] : Fin 11 → ℝ) v) ∧
      ∑ v, y v = 1 / 2 ∧ edgeW grotzsch y ≤ 1 / 50 := by sorry
