-- Prove2me | Theorems.hex_31.hex_3e.Thm_FactorialHypergraph_RainbowCover_pairwise_coprime
-- name    : FactorialHypergraph.RainbowCover.pairwise_coprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:32:55.990939+00:00
-- url     : https://prove2.me/theorems/313eb15d-a443-4f05-91bf-169e1a4e79c3
-- title:
--   Rainbow Cover: pairwise coprime
-- statement:
--   The primes of a rainbow edge cover are pairwise coprime.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CRTCover.lean#L49-L52
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CRTCover.lean#L49-L52

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover

theorem FactorialHypergraph.RainbowCover.pairwise_coprime (C : RainbowCover L) :
    (↑C.Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by sorry
