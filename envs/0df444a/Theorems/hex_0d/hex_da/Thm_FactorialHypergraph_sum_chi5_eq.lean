-- Prove2me | Theorems.hex_0d.hex_da.Thm_FactorialHypergraph_sum_chi5_eq
-- name    : FactorialHypergraph.sum_chi5_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:31.679394+00:00
-- url     : https://prove2.me/theorems/0dda0e12-72b5-5de2-b54f-a40ec2ee3532
-- title:
--   Factorial Hypergraph: sum chi5 eq
-- statement:
--   The exact value of the partial sums of `χ₅`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L68-L80
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L68-L80

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_chi5_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, chi5 n = if N % 5 = 1 then 1 else if N % 5 = 3 then -1 else 0 := by sorry
