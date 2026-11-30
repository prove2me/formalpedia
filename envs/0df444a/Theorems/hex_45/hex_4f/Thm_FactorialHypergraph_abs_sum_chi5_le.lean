-- Prove2me | Theorems.hex_45.hex_4f.Thm_FactorialHypergraph_abs_sum_chi5_le
-- name    : FactorialHypergraph.abs_sum_chi5_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:21.29413+00:00
-- url     : https://prove2.me/theorems/454fa0e9-6d4d-52cc-aad8-19b04081c7c1
-- title:
--   Factorial Hypergraph: abs sum chi5 le
-- statement:
--   The partial sums of `χ₅` are bounded by `1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L83-L85
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L83-L85

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_sum_chi5_le (N : ℕ) : |∑ n ∈ Finset.Icc 1 N, chi5 n| ≤ 1 := by sorry
