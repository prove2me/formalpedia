-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_of_theta_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:26:22.74104+00:00
-- url     : https://prove2.me/submissions/5f338e78-9253-4f2e-a5e9-7f10d6b8a2b7

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_b8.hex_e1.Thm_FactorialHypergraph_primeCountingUpper_const_of_theta_le

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution {c : ℝ} (hc : c < 1.02)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y :=
  primeCountingUpper_const_of_theta_le hc hθ
end FactorialHypergraph
