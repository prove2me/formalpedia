-- Prove2me | Theorems.hex_01.hex_58.Thm_FactorialHypergraph_factorial_add_two_sub_factorial_int
-- name    : FactorialHypergraph.factorial_add_two_sub_factorial_int
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:27:47.251461+00:00
-- url     : https://prove2.me/theorems/0158f2ce-c0f7-5d31-b3b6-3e87d076da1f
-- title:
--   Factorial Hypergraph: factorial add two sub factorial int
-- statement:
--   The key identity over `ℤ`, free of truncated subtraction.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L50-L55
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L50-L55

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.factorial_add_two_sub_factorial_int (i : ℕ) :
    ((i + 2).factorial : ℤ) - (i.factorial : ℤ) = (i.factorial : ℤ) * (i ^ 2 + 3 * i + 1) := by sorry
