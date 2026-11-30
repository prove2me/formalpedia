-- Prove2me | Theorems.hex_16.hex_95.Thm_FactorialHypergraph_centralBinom_le_pow
-- name    : FactorialHypergraph.centralBinom_le_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:44:02.169074+00:00
-- url     : https://prove2.me/theorems/16950a22-3eb6-517e-8247-00d61810de3c
-- title:
--   Factorial Hypergraph: central Binom le pow
-- statement:
--   `C(2n, n) ≤ (2n)^{π(2n)}`: the central binomial coefficient is the product of its
--   prime power divisors, each of which is at most `2n`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L35-L61
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L35-L61

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.centralBinom_le_pow (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ piCard (2 * n) := by sorry
