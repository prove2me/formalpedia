-- Prove2me | solution 2 for FactorialHypergraph.largePrimeFactorSetC_subset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:51.345234+00:00
-- url     : https://prove2.me/submissions/54ce4d6f-1f7d-4720-961b-940327f2a9b1

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (N : ℕ) :
    largePrimeFactorSetC c N ⊆ largePrimeFactorSetC c' N := by
  intro i hi
  simp only [largePrimeFactorSetC, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  obtain ⟨hI, q, hq, hdq, hlt⟩ := hi
  refine ⟨hI, q, hq, hdq, lt_of_le_of_lt ?_ hlt⟩
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hI.1
  have hnn : 0 ≤ (i:ℝ) * Real.log i := mul_nonneg (by linarith) (Real.log_nonneg h1)
  exact div_le_div_of_nonneg_left hnn hc hcc

