-- Prove2me | solution 1 for FactorialHypergraph.mem_primesIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:10:54.765617+00:00
-- url     : https://prove2.me/submissions/c988ece7-6518-43d3-b1c8-aa1510df9548

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {a b q : ℕ} : q ∈ primesIn a b ↔ (a < q ∧ q ≤ b) ∧ q.Prime := by
  simp [primesIn, Finset.mem_filter, Finset.mem_Ioc, and_assoc]
end FactorialHypergraph
