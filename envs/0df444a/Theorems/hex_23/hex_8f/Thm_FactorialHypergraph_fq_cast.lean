-- Prove2me | Theorems.hex_23.hex_8f.Thm_FactorialHypergraph_fq_cast
-- name    : FactorialHypergraph.fq_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:11.577022+00:00
-- url     : https://prove2.me/theorems/238f6494-f2d9-5179-9b97-df955be0cfdb
-- title:
--   Factorial Hypergraph: fq cast
-- statement:
--   The value of `f` viewed in `ℤ`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L47-L48
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L47-L48

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_cast (i : ℕ) : ((fq i : ℕ) : ℤ) = (i : ℤ) ^ 2 + 3 * (i : ℤ) + 1 := by sorry
