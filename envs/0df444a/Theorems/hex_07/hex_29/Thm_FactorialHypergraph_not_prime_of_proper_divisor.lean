-- Prove2me | Theorems.hex_07.hex_29.Thm_FactorialHypergraph_not_prime_of_proper_divisor
-- name    : FactorialHypergraph.not_prime_of_proper_divisor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:45.248623+00:00
-- url     : https://prove2.me/theorems/0729e249-d5db-52b1-bd97-274c14a8a722
-- title:
--   Factorial Hypergraph: not prime of proper divisor
-- statement:
--   The Factorial Hypergraph construction uses the not prime of proper divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L33-L36
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L33-L36

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.not_prime_of_proper_divisor {N d : ℕ} (hd : d ∣ N) (h1 : 1 < d) (h2 : d < N) :
    ¬ N.Prime := by sorry
