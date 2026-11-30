-- Prove2me | Theorems.hex_1f.hex_53.Thm_FactorialHypergraph_sum_inv_sq_Icc_le
-- name    : FactorialHypergraph.sum_inv_sq_Icc_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:23.533961+00:00
-- url     : https://prove2.me/theorems/1f5323c7-092e-5759-8dbd-b3020f141c24
-- title:
--   Factorial Hypergraph: sum inv sq Icc le
-- statement:
--   `∑_{2 ≤ n ≤ N} 1/n² ≤ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L197-L223
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L197-L223

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_sq_Icc_le (N : ℕ) : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by sorry
