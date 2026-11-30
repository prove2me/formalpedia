-- Prove2me | Theorems.hex_10.hex_78.Thm_P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d
-- name    : P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:42:57.663799+00:00
-- url     : https://prove2.me/theorems/1078cd10-9733-5d83-8b81-e5225afbfd84
-- title:
--   P2 M Factorial Hypergraph eventually prime Counting le of theta le  57b897c5445d: P2 M Factorial Hypergraph eventually prime Counting le of theta le  57b897c5445d
-- statement:
--   **Real-variable form, general constant.**  If `θ x ≤ c x` eventually and `c < b`,
--   then `π(x) ≤ b x / log x` for all large real `x`.
--
--   The proof is Abel summation (`Chebyshev.primeCounting_eq_theta_div_log_add_integral`)
--   together with the mathlib estimate `Chebyshev.integral_theta_div_log_sq_isLittleO`,
--   which shows that the secondary term is `o(x / log x)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L150-L169
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L150-L169

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d {b c : ℝ} (hc : c < b)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∀ᶠ x : ℝ in atTop, ((⌊x⌋₊.primeCounting : ℝ)) ≤ b * x / Real.log x := by sorry

alias «FactorialHypergraph».«eventually_primeCounting_le_of_theta_le'» := P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d
