-- Prove2me | Theorems.hex_13.hex_a9.Thm_FactorialHypergraph_exists_cover_from_data
-- name    : FactorialHypergraph.exists_cover_from_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:03.644049+00:00
-- url     : https://prove2.me/theorems/13a94e52-be33-5e93-a69e-ff8e19f76c37
-- title:
--   Factorial Hypergraph: exists cover from data
-- statement:
--   Assembling a rainbow edge cover out of the selected pairs and the individual primes.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L354-L451
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L354-L451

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

theorem FactorialHypergraph.exists_cover_from_data {L : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (U : Finset ℕ) (r : ℕ → ℕ)
    (hI : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i ∧ q i < L.factorial)
    (hqinj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j)
    (hU : U = (V L) \ (I.biUnion (fun i => ({i, i + 2} : Finset ℕ))))
    (hr : ∀ k ∈ U, (r k).Prime ∧ L < r k ∧ r k < L.factorial)
    (hrinj : ∀ k ∈ U, ∀ l ∈ U, k ≠ l → r k ≠ r l)
    (hqr : ∀ i ∈ I, ∀ k ∈ U, q i ≠ r k) :
    ∃ C : RainbowCover L,
      C.weight = (∑ i ∈ I, Real.log (q i)) + (∑ k ∈ U, Real.log (r k)) := by sorry
