-- Prove2me | Theorems.hex_35.hex_a8.Thm_FactorialHypergraph_four_mul_fq_add_five
-- name    : FactorialHypergraph.four_mul_fq_add_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:59.16805+00:00
-- url     : https://prove2.me/theorems/35a8c48b-5abc-44c7-8116-7fa1ce7840f2
-- title:
--   Factorial Hypergraph: four mul fq add five
-- statement:
--   **Equation (3.4)**: `(2i+3)² = 4 f(i) + 5`, over `ℕ`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L39-L40
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L39-L40

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.four_mul_fq_add_five (i : ℕ) : 4 * fq i + 5 = (2 * i + 3) ^ 2 := by sorry
