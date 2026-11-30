-- Prove2me | Theorems.hex_34.hex_be.Thm_FactorialHypergraph_fq_one_add_five_mul
-- name    : FactorialHypergraph.fq_one_add_five_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:40:16.023781+00:00
-- url     : https://prove2.me/theorems/34be8c41-95d7-49fe-849d-32f033b865e7
-- title:
--   Factorial Hypergraph: fq one add five mul
-- statement:
--   **Equation (3.6)**: `f(1 + 5t) = 5(1 + 5t + 5t²)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L88-L89
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L88-L89

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_one_add_five_mul (t : ℕ) : fq (1 + 5 * t) = 5 * (1 + 5 * t + 5 * t ^ 2) := by sorry
