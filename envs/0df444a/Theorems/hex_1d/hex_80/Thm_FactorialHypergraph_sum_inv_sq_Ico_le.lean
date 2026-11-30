-- Prove2me | Theorems.hex_1d.hex_80.Thm_FactorialHypergraph_sum_inv_sq_Ico_le
-- name    : FactorialHypergraph.sum_inv_sq_Ico_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:58.187185+00:00
-- url     : https://prove2.me/theorems/1d8099f3-0347-5712-af94-523fd00a06f6
-- title:
--   Factorial Hypergraph: sum inv sq Ico le
-- statement:
--   `∑_{2 ≤ n < N} 1/n² ≤ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L457-L479
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L457-L479

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_inv_sq_Ico_le (N : ℕ) : ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by sorry
