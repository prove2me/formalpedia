-- Prove2me | Theorems.hex_48.hex_9a.Thm_FactorialHypergraph_rootCount_prod_primes
-- name    : FactorialHypergraph.rootCount_prod_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:23.036374+00:00
-- url     : https://prove2.me/theorems/489afae1-6e4c-52ab-9b72-186bcb5cea41
-- title:
--   Factorial Hypergraph: root Count prod primes
-- statement:
--   The root count is multiplicative on squarefree products of distinct primes.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L59-L73
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L59-L73

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_prod_primes (S : Finset ℕ) (hS : ∀ ℓ ∈ S, Nat.Prime ℓ) :
    rootCount (∏ ℓ ∈ S, ℓ) = ∏ ℓ ∈ S, rootCount ℓ := by sorry
