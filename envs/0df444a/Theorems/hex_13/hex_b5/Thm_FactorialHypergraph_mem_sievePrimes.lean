-- Prove2me | Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes
-- name    : FactorialHypergraph.mem_sievePrimes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:14.749236+00:00
-- url     : https://prove2.me/theorems/13b59cf4-f07c-54c6-96b4-42fa242b0aba
-- title:
--   Factorial Hypergraph: mem sieve Primes
-- statement:
--   The Factorial Hypergraph construction uses the mem sieve Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L160-L162
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L160-L162

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_sievePrimes {m ℓ : ℕ} {z : ℝ} :
    ℓ ∈ sievePrimes m z ↔ ℓ ≤ ⌊z⌋₊ ∧ Nat.Prime ℓ ∧ ¬ (ℓ ∣ 10 * m) := by sorry
