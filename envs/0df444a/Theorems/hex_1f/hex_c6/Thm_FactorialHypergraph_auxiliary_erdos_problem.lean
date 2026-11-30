-- Prove2me | Theorems.hex_1f.hex_c6.Thm_FactorialHypergraph_auxiliary_erdos_problem
-- name    : FactorialHypergraph.auxiliary_erdos_problem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:16.230128+00:00
-- url     : https://prove2.me/theorems/1fc653d7-ac7b-4eaf-8cff-6bead2bc1042
-- title:
--   Factorial Hypergraph: auxiliary erdos problem
-- statement:
--   CONDITIONAL.  The qualitative auxiliary problem of Erdős: for every sufficiently
--   large `L` there is an integer `n ∈ (L!, (L+1)!]`, all of whose prime factors exceed `L`,
--   such that `n - k!` is composite for every `1 ≤ k ≤ L`.
--
--   This is *not* Erdős Problem 1059: nothing is claimed about `n` being prime.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L788-L815
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L788-L815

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

theorem FactorialHypergraph.auxiliary_erdos_problem (h : AnalyticInputs) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ n : ℕ,
      L.factorial < n ∧
      n ≤ (L + 1).factorial ∧
      (∀ p : ℕ, p.Prime → p ∣ n → L < p) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial := by sorry
