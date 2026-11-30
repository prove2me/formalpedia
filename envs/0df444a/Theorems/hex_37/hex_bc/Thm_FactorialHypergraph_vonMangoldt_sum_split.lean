-- Prove2me | Theorems.hex_37.hex_bc.Thm_FactorialHypergraph_vonMangoldt_sum_split
-- name    : FactorialHypergraph.vonMangoldt_sum_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:08.016756+00:00
-- url     : https://prove2.me/theorems/37bc54f3-754d-5e69-9d50-61612e67420f
-- title:
--   Factorial Hypergraph: von Mangoldt sum split
-- statement:
--   Splitting the von Mangoldt sum into its prime part and its prime-power part.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L208-L215
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L208-L215

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.vonMangoldt_sum_split (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, vonMangoldt n / n
      = primeLogSum N + ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, vonMangoldt n / n := by sorry
