-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_of_pnt_psi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:40:16.113247+00:00
-- url     : https://prove2.me/submissions/29c82588-c9f8-43c4-84c7-061ebf5d0ccf

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_cd.hex_d7.Thm_FactorialHypergraph_primeCountingUpper_of_theta_le
import Theorems.hex_89.hex_13.Thm_FactorialHypergraph_theta_le_of_pnt_psi

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (h : Tendsto (fun x : ℝ => ψ x / x) atTop (nhds 1)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y :=
  primeCountingUpper_of_theta_le (by norm_num) (theta_le_of_pnt_psi h)
end FactorialHypergraph
