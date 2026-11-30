-- Prove2me | Theorems.hex_2c.hex_0c.Thm_FactorialHypergraph_fq_le_cube
-- name    : FactorialHypergraph.fq_le_cube
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:04.132694+00:00
-- url     : https://prove2.me/theorems/2c0caf5c-ae79-50f1-af8d-61516118cc55
-- title:
--   Factorial Hypergraph: fq le cube
-- statement:
--   The Factorial Hypergraph construction uses the fq le cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L153-L155
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L153-L155

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_le_cube {N : ℕ} (hN : 4 ≤ N) : fq N ≤ N ^ 3 := by sorry
