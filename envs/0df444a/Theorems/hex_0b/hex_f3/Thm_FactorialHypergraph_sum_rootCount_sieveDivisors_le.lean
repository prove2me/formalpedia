-- Prove2me | Theorems.hex_0b.hex_f3.Thm_FactorialHypergraph_sum_rootCount_sieveDivisors_le
-- name    : FactorialHypergraph.sum_rootCount_sieveDivisors_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:36.165026+00:00
-- url     : https://prove2.me/theorems/0bf30b41-d349-5370-88a3-de02c765c280
-- title:
--   Factorial Hypergraph: sum root Count sieve Divisors le
-- statement:
--   `∑_{d ∣ ∏P, d ≤ D} ρ(d) ≤ D (1 + log D)`, using `ρ(d) ≤ τ(d)` and `∑_{d ≤ M} τ(d) ≤ M(1+log M)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L258-L283
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L258-L283

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_rootCount_sieveDivisors_le (m : ℕ) (z D : ℝ) (hD : 1 ≤ D) :
    ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D), (rootCount d : ℝ)
      ≤ D * (1 + Real.log D) := by sorry
