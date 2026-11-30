-- Prove2me | Theorems.hex_44.hex_99.Thm_FactorialHypergraph_sum_cChi_invLog
-- name    : FactorialHypergraph.sum_cChi_invLog
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:41.900955+00:00
-- url     : https://prove2.me/theorems/449919fd-e06c-489a-ba1e-ca8bbf1ac48c
-- title:
--   Factorial Hypergraph: sum c Chi inv Log
-- statement:
--   The Factorial Hypergraph construction uses the sum c Chi inv Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L337-L351
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L337-L351

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_cChi_invLog (N : ℕ) :
    ∑ n ∈ Finset.Ioc 1 N, cChi n * invLog n = ∑ p ∈ primesLE N, chi5 p / p := by sorry
