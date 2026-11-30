-- Prove2me | Theorems.hex_06.hex_32.Thm_FactorialHypergraph_sum_inv_primes_chi5_of_progressions
-- name    : FactorialHypergraph.sum_inv_primes_chi5_of_progressions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:12.489132+00:00
-- url     : https://prove2.me/theorems/06320335-f1e4-4b41-88ea-11c3b9034217
-- title:
--   Factorial Hypergraph: sum inv primes chi5 of progressions
-- statement:
--   **The Mertens input in the form used below.**  Conditional on `MertensProgressions`, the
--   sum of the reciprocals of the primes `p ≤ N` with `χ₅(p) = 1` is `(log log N)/2 + O(1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean#L62-L108
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean#L62-L108

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_primes_chi5_of_progressions (h : MertensProgressions) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        - Real.log (Real.log N) / 2| ≤ C := by sorry
