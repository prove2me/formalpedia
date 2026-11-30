-- Prove2me | Theorems.hex_2a.hex_a4.Thm_FactorialHypergraph_div_log_le_aux
-- name    : FactorialHypergraph.div_log_le_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:44.733577+00:00
-- url     : https://prove2.me/theorems/2aa484eb-c1cd-54e9-b116-b37f4edf2ab3
-- title:
--   Factorial Hypergraph: div log le aux
-- statement:
--   `H / log H ≤ 8 L /(m log L)` when `H ≤ 2L/m` and `log L / 4 ≤ log H`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L289-L299
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L289-L299

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.div_log_le_aux {L m HR : ℝ} (hL0 : 0 < L) (hmR0 : 0 < m)
    (hHR2 : HR ≤ 2 * L / m) (hlogL100 : (100:ℝ) ≤ Real.log L)
    (hlogHRlow : Real.log L / 4 ≤ Real.log HR) (hlogHRpos : 0 < Real.log HR) :
    HR / Real.log HR ≤ 8 * (L / (m * Real.log L)) := by sorry
