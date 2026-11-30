-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_of_pnt_theta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:10:57.669569+00:00
-- url     : https://prove2.me/submissions/84fe4472-2bc4-4c72-91ec-bffda70aa3a2

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_cd.hex_d7.Thm_FactorialHypergraph_primeCountingUpper_of_theta_le
import Theorems.hex_5e.hex_a2.Thm_FactorialHypergraph_theta_le_of_pnt_theta

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (h : Tendsto (fun x : ℝ => θ x / x) atTop (nhds 1)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y :=
  primeCountingUpper_of_theta_le (by norm_num) (theta_le_of_pnt_theta h)
end FactorialHypergraph
