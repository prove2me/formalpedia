-- Prove2me | Theorems.hex_09.hex_51.Thm_FactorialHypergraph_factorial_mul_prod_Ioc
-- name    : FactorialHypergraph.factorial_mul_prod_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:27:28.64316+00:00
-- url     : https://prove2.me/theorems/09512ebf-e0b1-5284-a494-2f52daabaea0
-- title:
--   Factorial Hypergraph: factorial mul prod Ioc
-- statement:
--   `i! · ∏_{r = i+1}^{j} r = j!` for `i ≤ j`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L20-L34
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L20-L34

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.factorial_mul_prod_Ioc {i j : ℕ} (h : i ≤ j) :
    i.factorial * ∏ r ∈ Finset.Ioc i j, r = j.factorial := by sorry
