-- Prove2me | solution 1 for FactorialHypergraph.AnalyticInputs.of_wienerIkehara
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:17:15.186788+00:00
-- url     : https://prove2.me/submissions/7667c93d-8964-4327-ad13-70a7d29e4584

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_65.hex_97.Thm_FactorialHypergraph_largePrimeInputs_of_wienerIkehara
import Theorems.hex_f9.hex_51.Thm_FactorialHypergraph_AnalyticInputs_of_largePrimeInputs


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
namespace AnalyticInputs
theorem _root_.solution (hWI : WienerIkeharaTheorem)
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs :=
  AnalyticInputs.of_largePrimeInputs (largePrimeInputs_of_wienerIkehara hWI) h3
end AnalyticInputs
end FactorialHypergraph
