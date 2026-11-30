-- Prove2me | solution 1 for FactorialHypergraph.AnalyticInputs.of_largePrimeInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:32:18.952747+00:00
-- url     : https://prove2.me/submissions/d0e8bc52-6b9c-4002-81af-8b3860b6412f

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_73.hex_4f.Thm_FactorialHypergraph_largePrimeFactor_of_inputs
import Theorems.hex_f1.hex_23.Thm_FactorialHypergraph_AnalyticInputs_of_two


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
namespace AnalyticInputs
theorem _root_.solution (h : LargePrimeInputs)
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs :=
  AnalyticInputs.of_two (largePrimeFactor_of_inputs h) h3
end AnalyticInputs
end FactorialHypergraph
