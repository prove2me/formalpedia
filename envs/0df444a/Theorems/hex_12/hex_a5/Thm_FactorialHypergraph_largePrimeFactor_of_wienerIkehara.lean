-- Prove2me | Theorems.hex_12.hex_a5.Thm_FactorialHypergraph_largePrimeFactor_of_wienerIkehara
-- name    : FactorialHypergraph.largePrimeFactor_of_wienerIkehara
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:12:21.057797+00:00
-- url     : https://prove2.me/theorems/12a5de4b-406f-566a-ac86-5ff41f269de3
-- title:
--   Factorial Hypergraph: large Prime Factor of wiener Ikehara
-- statement:
--   **CONDITIONAL on the Wiener–Ikehara Tauberian theorem**: the analytic input (A2),
--   i.e. Lemma 3.2 of the manuscript, verbatim as the field
--   `AnalyticInputs.largePrimeFactor`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L38-L40
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L38-L40

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.largePrimeFactor_of_wienerIkehara (hWI : WienerIkeharaTheorem) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by sorry
