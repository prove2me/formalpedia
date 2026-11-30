-- Prove2me | solution 2 for FactorialHypergraph.mem_largePrimeFactorSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:19:59.984151+00:00
-- url     : https://prove2.me/submissions/d80e15d9-172d-4a00-90f4-7b49f733c171

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem solution {N i : ℕ} :
    i ∈ largePrimeFactorSet N ↔
      (1 ≤ i ∧ i ≤ N) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ (i : ℝ) * Real.log i / 40 < q := by
  classical
  simp only [largePrimeFactorSet, largePrimeFactorSetC, Finset.mem_filter, Finset.mem_Icc]

