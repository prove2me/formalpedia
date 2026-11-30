-- Prove2me | Theorems.hex_08.hex_2a.Thm_FactorialHypergraph_card_le_rootCount
-- name    : FactorialHypergraph.card_le_rootCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:21.116504+00:00
-- url     : https://prove2.me/theorems/082a10c5-4a61-5039-b82a-001bfede03fb
-- title:
--   Factorial Hypergraph: card le root Count
-- statement:
--   A set of pairwise incongruent (modulo `pᵃ`) roots of `f` modulo `pᵃ` injects into the
--   set of roots of `f` modulo `p`; hence it has at most `ρ(p)` elements.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L169-L186
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L169-L186

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_le_rootCount {p a : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (s : Finset ℕ) (hincong : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD p ^ a] → i = j)
    (hdvd : ∀ i ∈ s, p ^ a ∣ fq i) : s.card ≤ rootCount p := by sorry
