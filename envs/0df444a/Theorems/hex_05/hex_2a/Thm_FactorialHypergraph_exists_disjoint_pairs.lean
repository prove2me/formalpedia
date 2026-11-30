-- Prove2me | Theorems.hex_05.hex_2a.Thm_FactorialHypergraph_exists_disjoint_pairs
-- name    : FactorialHypergraph.exists_disjoint_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:59.880187+00:00
-- url     : https://prove2.me/theorems/052ae74e-2a61-5697-ac9f-8b2ca33211e1
-- title:
--   Factorial Hypergraph: exists disjoint pairs
-- statement:
--   The independent-set step of Proposition 5.1: the auxiliary conflict graph on the good
--   indices has maximum degree at most `3`, so a quarter of them can be selected with pairwise
--   distinct primes and pairwise disjoint designated pairs `{i, i+2}`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L176-L291
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L176-L291

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.exists_disjoint_pairs {L : ℕ} (S : Finset ℕ) (q : ℕ → ℕ)
    (hS : ∀ i ∈ S, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i) (_hL : 5 < L) :
    ∃ I ⊆ S, (S.card : ℝ) ≤ 4 * (I.card : ℝ) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 2 ≠ j ∧ j + 2 ≠ i) := by sorry
