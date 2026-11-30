-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_fortieth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:04.669127+00:00
-- url     : https://prove2.me/submissions/645a46dc-50a3-4408-8ee4-de5d18ef6acc

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_4d.hex_63.Thm_FactorialHypergraph_largePrimeFactor_of_estimates
import Theorems.hex_72.hex_30.Thm_FactorialHypergraph_mertensRoots_unconditional
import Theorems.hex_6c.hex_c6.Thm_FactorialHypergraph_primeCountingUpper_two


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by
  have h := largePrimeFactor_of_estimates (c := 40) (kap := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    mertensRoots_unconditional primeCountingUpper_two
  simpa [largePrimeFactorSet] using h
end FactorialHypergraph
