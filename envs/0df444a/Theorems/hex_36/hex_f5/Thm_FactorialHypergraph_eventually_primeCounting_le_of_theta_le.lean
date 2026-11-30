-- Prove2me | Theorems.hex_36.hex_f5.Thm_FactorialHypergraph_eventually_primeCounting_le_of_theta_le
-- name    : FactorialHypergraph.eventually_primeCounting_le_of_theta_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:19.740322+00:00
-- url     : https://prove2.me/theorems/36f5dd52-9bc2-4690-870d-eea853f21133
-- title:
--   Factorial Hypergraph: eventually prime Counting le of theta le
-- statement:
--   **Real-variable form** with the constant `1.02` required by the field.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L172-L175
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L172-L175

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.eventually_primeCounting_le_of_theta_le {c : ℝ} (hc : c < 1.02)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∀ᶠ x : ℝ in atTop, ((⌊x⌋₊.primeCounting : ℝ)) ≤ 1.02 * x / Real.log x := by sorry
