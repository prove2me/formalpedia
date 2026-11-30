-- Prove2me | Theorems.hex_23.hex_98.Thm_FactorialHypergraph_sum_Icc_le_prod_primesBelow
-- name    : FactorialHypergraph.sum_Icc_le_prod_primesBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:25.76426+00:00
-- url     : https://prove2.me/theorems/23986afc-4646-5f05-a4ad-b0bda7b19ad6
-- title:
--   Factorial Hypergraph: sum Icc le prod primes Below
-- statement:
--   **Euler-product majorisation.**  For a nonnegative multiplicative `f` with `f 1 = 1`,
--   the sum of `f` over `1 ≤ m ≤ N` is at most the product over the primes `p ≤ N` of the
--   truncated local sums `∑_{e ≤ E} f(p^e)`, provided `N < 2^(E+1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L128-L146
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L128-L146

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_Icc_le_prod_primesBelow (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) (N E : ℕ)
    (hE : N < 2 ^ (E + 1)) :
    ∑ m ∈ Finset.Icc 1 N, f m
      ≤ ∏ p ∈ Nat.primesBelow (N + 1), ∑ e ∈ Finset.range (E + 1), f (p ^ e) := by sorry
