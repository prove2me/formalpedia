-- Prove2me | Theorems.hex_47.hex_98.Thm_FactorialHypergraph_geom_range_le
-- name    : FactorialHypergraph.geom_range_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:52.703759+00:00
-- url     : https://prove2.me/theorems/4798644e-2a79-5e0f-a40b-eb3457f60712
-- title:
--   Factorial Hypergraph: geom range le
-- statement:
--   Geometric series bound: `∑_{i < n} r^i ≤ 1/(1-r)` for `0 ≤ r < 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L82-L89
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L82-L89

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.geom_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by sorry
