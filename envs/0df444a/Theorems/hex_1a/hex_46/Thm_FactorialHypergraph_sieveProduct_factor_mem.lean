-- Prove2me | Theorems.hex_1a.hex_46.Thm_FactorialHypergraph_sieveProduct_factor_mem
-- name    : FactorialHypergraph.sieveProduct_factor_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:39.167168+00:00
-- url     : https://prove2.me/theorems/1a46f88c-7bae-58f2-a51f-fb62a07bd443
-- title:
--   Factorial Hypergraph: sieve Product factor mem
-- statement:
--   Each factor of the sieve product lies in `(0, 1]`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L199-L216
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L199-L216

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sieveProduct_factor_mem {m ℓ : ℕ} {z : ℝ} (hℓ : ℓ ∈ sievePrimes m z) :
    0 < 1 - (rootCount ℓ : ℝ) / (ℓ : ℝ) ∧ 1 - (rootCount ℓ : ℝ) / (ℓ : ℝ) ≤ 1 := by sorry
