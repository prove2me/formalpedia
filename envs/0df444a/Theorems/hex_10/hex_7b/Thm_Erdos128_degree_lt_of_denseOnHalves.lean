-- Prove2me | Theorems.hex_10.hex_7b.Thm_Erdos128_degree_lt_of_denseOnHalves
-- name    : Erdos128.degree_lt_of_denseOnHalves
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:24.539817+00:00
-- url     : https://prove2.me/theorems/107b88b4-37f0-5d74-a68d-e86d40a9b3f1
-- title:
--   In a triangle-free graph that is dense on halves, every vertex has degree below ⌊n/2⌋
-- statement:
--   In a triangle-free graph that is dense on halves, every vertex has degree below `⌊n/2⌋`: its neighbourhood is an independent set.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Basic.lean#L81-L95

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.degree_lt_of_denseOnHalves {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) (hG : DenseOnHalves G) (v : V) :
    2 * G.degree v + 1 < Fintype.card V := by sorry
