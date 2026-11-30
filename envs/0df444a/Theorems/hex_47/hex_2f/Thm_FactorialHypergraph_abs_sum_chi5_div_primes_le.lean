-- Prove2me | Theorems.hex_47.hex_2f.Thm_FactorialHypergraph_abs_sum_chi5_div_primes_le
-- name    : FactorialHypergraph.abs_sum_chi5_div_primes_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:38.070483+00:00
-- url     : https://prove2.me/theorems/472f7a0e-6474-533c-b3a7-6015d74fef18
-- title:
--   Factorial Hypergraph: abs sum chi5 div primes le
-- statement:
--   **`∑_{p ≤ N} χ₅(p)/p = O(1)`**, unconditionally.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L356-L371
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L356-L371

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.abs_sum_chi5_div_primes_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |∑ p ∈ primesLE N, chi5 p / p| ≤ C := by sorry
