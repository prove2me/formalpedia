-- Prove2me | Theorems.hex_16.hex_a8.Thm_FactorialHypergraph_sum_inv_sq_primes_le
-- name    : FactorialHypergraph.sum_inv_sq_primes_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:28.361151+00:00
-- url     : https://prove2.me/theorems/16a8d09a-409f-5000-b75d-56b9ea488c65
-- title:
--   Factorial Hypergraph: sum inv sq primes le
-- statement:
--   `∑_{p ≤ N} 1/p² ≤ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L226-L232
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L226-L232

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_sq_primes_le (N : ℕ) :
    ∑ p ∈ Nat.primesBelow (N + 1), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by sorry
