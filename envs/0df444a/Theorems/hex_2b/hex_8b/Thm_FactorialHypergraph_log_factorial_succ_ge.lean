-- Prove2me | Theorems.hex_2b.hex_8b.Thm_FactorialHypergraph_log_factorial_succ_ge
-- name    : FactorialHypergraph.log_factorial_succ_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:54.447115+00:00
-- url     : https://prove2.me/theorems/2b8bd8b8-5126-5216-b403-1caf679fd0ed
-- title:
--   Factorial Hypergraph: log factorial succ ge
-- statement:
--   `log ((L+1)!) ≥ L log L - 2L` for `L ≥ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L48-L58
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L48-L58

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.log_factorial_succ_ge {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * Real.log L - 2 * L ≤ Real.log (((L + 1).factorial : ℝ)) := by sorry
