-- Prove2me | Theorems.hex_3b.hex_70.Thm_Erdos128_Slab_c5_zero
-- name    : Erdos128.Slab.c5_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:38.445017+00:00
-- url     : https://prove2.me/theorems/3b700ba3-56df-5ba1-96c2-8fb4a0c0e1ba
-- title:
--   The C₅ lemma with the largest non-adjacent pair at positions 0, 2
-- statement:
--   The C₅ lemma with the largest non-adjacent pair at positions `0, 2`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L89-L121

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.c5_zero (m0 m1 m2 m3 m4 : ℝ) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3)
    (h4 : 0 ≤ m4) (hs : m0 + m1 + m2 + m3 + m4 = 1)
    (hP1 : m1 + m3 ≤ m0 + m2) (hP4 : m4 + m1 ≤ m0 + m2) :
    ∃ z0 z1 z2 z3 z4 : ℝ, (0 ≤ z0 ∧ z0 ≤ m0) ∧ (0 ≤ z1 ∧ z1 ≤ m1) ∧ (0 ≤ z2 ∧ z2 ≤ m2) ∧
      (0 ≤ z3 ∧ z3 ≤ m3) ∧ (0 ≤ z4 ∧ z4 ≤ m4) ∧ z0 + z1 + z2 + z3 + z4 = 1 / 2 ∧
      z0 * z1 + z1 * z2 + z2 * z3 + z3 * z4 + z4 * z0 ≤
        max 0 (1 / 50 - 3 / 20 * (m0 + m2 - 2 / 5)) := by sorry
