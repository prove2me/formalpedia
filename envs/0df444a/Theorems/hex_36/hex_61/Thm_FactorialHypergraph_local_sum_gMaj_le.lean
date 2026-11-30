-- Prove2me | Theorems.hex_36.hex_61.Thm_FactorialHypergraph_local_sum_gMaj_le
-- name    : FactorialHypergraph.local_sum_gMaj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:09.608057+00:00
-- url     : https://prove2.me/theorems/3661d3ea-01b1-519a-939d-d416d0c53606
-- title:
--   Factorial Hypergraph: local sum g Maj le
-- statement:
--   The local sum of the majorant at a prime is at most `1 + gLoc p/(p-1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L151-L182
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L151-L182

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.local_sum_gMaj_le {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), gMaj (p ^ e) / (p ^ e : ℝ) ≤ 1 + gLoc p / ((p : ℝ) - 1) := by sorry
