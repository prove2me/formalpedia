-- Prove2me | Theorems.hex_2f.hex_a4.Thm_FactorialHypergraph_sum_log_eq_log_factorial
-- name    : FactorialHypergraph.sum_log_eq_log_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:13.07777+00:00
-- url     : https://prove2.me/theorems/2fa46cc6-6c22-5d00-b763-1af43e636689
-- title:
--   Factorial Hypergraph: sum log eq log factorial
-- statement:
--   `∑_{n ≤ N} log n = log N!`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L42-L51
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L42-L51

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log n = Real.log (N.factorial : ℝ) := by sorry
