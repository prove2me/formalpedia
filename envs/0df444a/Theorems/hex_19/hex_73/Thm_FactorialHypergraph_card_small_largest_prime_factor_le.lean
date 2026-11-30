-- Prove2me | Theorems.hex_19.hex_73.Thm_FactorialHypergraph_card_small_largest_prime_factor_le
-- name    : FactorialHypergraph.card_small_largest_prime_factor_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:57.851272+00:00
-- url     : https://prove2.me/theorems/1973cb82-b821-551c-8f60-7334c009549f
-- title:
--   Factorial Hypergraph: card small largest prime factor le
-- statement:
--   **The discard step of Lemma 3.2.**  The number of indices `1 ≤ i ≤ N` for which `f(i)`
--   has a prime factor `q` with `i < q ≤ y` is at most `2π(y)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L405-L444
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L405-L444

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.card_small_largest_prime_factor_le (N y : ℕ) :
    ((Finset.Icc 1 N).filter
        (fun i => ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q ∧ q ≤ y)).card
      ≤ 2 * ((Finset.range (y + 1)).filter Nat.Prime).card := by sorry
