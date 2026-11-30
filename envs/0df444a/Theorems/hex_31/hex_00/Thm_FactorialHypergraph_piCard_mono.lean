-- Prove2me | Theorems.hex_31.hex_00.Thm_FactorialHypergraph_piCard_mono
-- name    : FactorialHypergraph.piCard_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:20.711922+00:00
-- url     : https://prove2.me/theorems/3100a21c-e303-5c00-b9bc-79cacf7380c9
-- title:
--   Factorial Hypergraph: pi Card mono
-- statement:
--   `π` is monotone.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L102-L106
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L102-L106

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.piCard_mono {a b : ℕ} (hab : a ≤ b) : piCard a ≤ piCard b := by sorry
