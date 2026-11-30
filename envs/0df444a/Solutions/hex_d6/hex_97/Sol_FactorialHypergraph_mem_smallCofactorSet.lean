-- Prove2me | solution 1 for FactorialHypergraph.mem_smallCofactorSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:15:24.464277+00:00
-- url     : https://prove2.me/submissions/ef94be65-80aa-4578-b677-6fc89ec14218

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {α : ℝ} {L i : ℕ} :
    i ∈ smallCofactorSet α L ↔
      (1 ≤ i ∧ i ≤ L) ∧
        ∃ m q : ℕ, q.Prime ∧ fq i = m * q ∧ (m : ℝ) ≤ (L : ℝ) ^ α ∧ L < q := by
  simp [smallCofactorSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]
end FactorialHypergraph
