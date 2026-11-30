-- Prove2me | solution 1 for FactorialHypergraph.mem_largePrimeFactorSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:24.654478+00:00
-- url     : https://prove2.me/submissions/ba1524d7-5bc9-4af6-bea0-b08796369191

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Theorems.hex_a9.hex_90.Thm_FactorialHypergraph_mem_largePrimeFactorSetC

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {N i : ℕ} :
    i ∈ largePrimeFactorSet N ↔
      (1 ≤ i ∧ i ≤ N) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ (i : ℝ) * Real.log i / 40 < q :=
  mem_largePrimeFactorSetC
end FactorialHypergraph
