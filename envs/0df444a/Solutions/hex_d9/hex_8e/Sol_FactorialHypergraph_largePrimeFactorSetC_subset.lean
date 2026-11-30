-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactorSetC_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:49:37.895709+00:00
-- url     : https://prove2.me/submissions/1f137193-b399-497e-9e28-0b3c5a8b5732

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Theorems.hex_a9.hex_90.Thm_FactorialHypergraph_mem_largePrimeFactorSetC

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (N : ℕ) :
    largePrimeFactorSetC c N ⊆ largePrimeFactorSetC c' N := by
  classical
  intro i hi
  rw [mem_largePrimeFactorSetC] at hi ⊢
  obtain ⟨⟨hi1, hiN⟩, q, hqp, hqd, hq⟩ := hi
  refine ⟨⟨hi1, hiN⟩, q, hqp, hqd, lt_of_le_of_lt ?_ hq⟩
  have hlog : (0 : ℝ) ≤ Real.log i := Real.log_nonneg (by exact_mod_cast hi1)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  gcongr
end FactorialHypergraph
