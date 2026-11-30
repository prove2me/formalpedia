-- Prove2me | Theorems.hex_13.hex_81.Thm_FactorialHypergraph_sum_log_eq_sum_vonMangoldt_mul_floor
-- name    : FactorialHypergraph.sum_log_eq_sum_vonMangoldt_mul_floor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:00:13.522369+00:00
-- url     : https://prove2.me/theorems/13818f21-59c1-5dbb-b5b1-7cbf8569912d
-- title:
--   Factorial Hypergraph: sum log eq sum von Mangoldt mul floor
-- statement:
--   `∑_{n ≤ N} log n = ∑_{d ≤ N} Λ(d) ⌊N/d⌋`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L100-L108
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L100-L108

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_log_eq_sum_vonMangoldt_mul_floor (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log n
      = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by sorry
