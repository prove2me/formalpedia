-- Prove2me | Theorems.hex_2d.hex_88.Thm_FactorialHypergraph_factorial_modEq_of_dvd_fq
-- name    : FactorialHypergraph.factorial_modEq_of_dvd_fq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:27:59.046769+00:00
-- url     : https://prove2.me/theorems/2d8893dd-79d7-50d8-a118-ea3d90a3551e
-- title:
--   Factorial Hypergraph: factorial mod Eq of dvd fq
-- statement:
--   A prime dividing `f(i) = i² + 3i + 1` forces the collision `i! ≡ (i+2)! (mod q)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L101-L107
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L101-L107

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.factorial_modEq_of_dvd_fq {i q : ℕ} (h : q ∣ fq i) :
    i.factorial ≡ (i + 2).factorial [MOD q] := by sorry
