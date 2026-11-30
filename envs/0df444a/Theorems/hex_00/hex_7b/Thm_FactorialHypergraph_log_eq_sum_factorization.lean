-- Prove2me | Theorems.hex_00.hex_7b.Thm_FactorialHypergraph_log_eq_sum_factorization
-- name    : FactorialHypergraph.log_eq_sum_factorization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:41.385441+00:00
-- url     : https://prove2.me/theorems/007b5aa8-071e-5afc-93cf-139d4de2a215
-- title:
--   Factorial Hypergraph: log eq sum factorization
-- statement:
--   `log n = ∑_{p ∈ S} v_p(n) log p` for any finset `S` containing the prime factors.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L274-L289
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L274-L289

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hSp : ∀ p ∈ S, p.Prime) (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, ((n.factorization p : ℕ) : ℝ) * Real.log p := by sorry
