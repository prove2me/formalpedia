-- Prove2me | solution 1 for FactorialHypergraph.AnalyticInputs.of_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:40:20.798125+00:00
-- url     : https://prove2.me/submissions/4d754249-3bf8-42ec-b429-ebccacb9ade5

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Theorems.hex_aa.hex_6f.Thm_FactorialHypergraph_prime_supply

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
namespace AnalyticInputs
theorem _root_.solution
    (h2 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ))
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs :=
  ⟨prime_supply, h2, h3⟩
end AnalyticInputs
end FactorialHypergraph
