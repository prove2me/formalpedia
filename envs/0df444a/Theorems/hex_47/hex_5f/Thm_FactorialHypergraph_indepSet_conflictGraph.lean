-- Prove2me | Theorems.hex_47.hex_5f.Thm_FactorialHypergraph_indepSet_conflictGraph
-- name    : FactorialHypergraph.indepSet_conflictGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:30:57.83685+00:00
-- url     : https://prove2.me/theorems/475f21a1-a724-4d45-85b9-b16e82a42d82
-- title:
--   Factorial Hypergraph: indep Set conflict Graph
-- statement:
--   An independent set of the conflict graph consists of members with pairwise distinct
--   colours and pairwise disjoint designated subsets.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/ConflictGraph.lean#L137-L147
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/ConflictGraph.lean#L137-L147

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem FactorialHypergraph.indepSet_conflictGraph {ι : Type*} [DecidableEq ι] (col : ι → ℕ) (B : ι → Finset ℕ)
    (s : Finset ι) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ (conflictGraph col B).Adj x y) :
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → col x ≠ col y) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (B x) (B y)) := by sorry
