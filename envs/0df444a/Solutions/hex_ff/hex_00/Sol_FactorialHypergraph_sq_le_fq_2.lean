-- Prove2me | solution 2 for FactorialHypergraph.sq_le_fq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:01:45.128693+00:00
-- url     : https://prove2.me/submissions/460527b6-4762-4911-9daa-f9f0c5fe0ce2

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (i : ℕ) : i ^ 2 ≤ fq i := by
  unfold fq
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

