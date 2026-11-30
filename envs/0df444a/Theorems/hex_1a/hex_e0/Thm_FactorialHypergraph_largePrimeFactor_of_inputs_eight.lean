-- Prove2me | Theorems.hex_1a.hex_e0.Thm_FactorialHypergraph_largePrimeFactor_of_inputs_eight
-- name    : FactorialHypergraph.largePrimeFactor_of_inputs_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:33.143375+00:00
-- url     : https://prove2.me/theorems/1ae0859b-86d7-5d7c-b462-9b3c598ec848
-- title:
--   Factorial Hypergraph: large Prime Factor of inputs eight
-- statement:
--   **CONDITIONAL on `LargePrimeInputs`.**  Lemma 3.2 of the manuscript **with the
--   manuscript's own threshold constant** `1/8`:
--   `#{1 ≤ i ≤ N : P⁺(f(i)) > (1/8) i log i} ≥ N/5` for all large `N`.
--
--   This is the exact statement of the manuscript.  It needs the sharper prime-counting bound
--   `π(y) ≤ 1.02 y/log y` (the field `LargePrimeInputs.primeCountingUpper`), because with the
--   threshold constant `8` the discard step removes `2κ/8 · N` indices, and `0.27` requires
--   `κ ≤ 1.08`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L715-L718
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L715-L718

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.largePrimeFactor_of_inputs_eight (h : LargePrimeInputs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSetC 8 N).card : ℝ) := by sorry
