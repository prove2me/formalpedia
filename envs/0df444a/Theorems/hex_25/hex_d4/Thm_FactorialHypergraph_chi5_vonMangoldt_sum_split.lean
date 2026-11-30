-- Prove2me | Theorems.hex_25.hex_d4.Thm_FactorialHypergraph_chi5_vonMangoldt_sum_split
-- name    : FactorialHypergraph.chi5_vonMangoldt_sum_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:16:25.435091+00:00
-- url     : https://prove2.me/theorems/25d442b8-fee2-4814-92bb-da200d1bd634
-- title:
--   Factorial Hypergraph: chi5 von Mangoldt sum split
-- statement:
--   Splitting the twisted von Mangoldt sum into its prime part and its prime-power part.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L218-L224
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L218-L224

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.chi5_vonMangoldt_sum_split (N : ℕ) :
    U N = primeChiLogSum N + ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, chi5 n * vonMangoldt n / n := by sorry
