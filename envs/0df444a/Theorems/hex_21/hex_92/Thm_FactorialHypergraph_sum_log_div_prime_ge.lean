-- Prove2me | Theorems.hex_21.hex_92.Thm_FactorialHypergraph_sum_log_div_prime_ge
-- name    : FactorialHypergraph.sum_log_div_prime_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:11:09.782225+00:00
-- url     : https://prove2.me/theorems/2192819a-fd06-5e24-a262-58df9ebda2de
-- title:
--   Factorial Hypergraph: sum log div prime ge
-- statement:
--   **Mertens' first theorem, prime form, lower bound.**
--   `log N - C ≤ ∑_{p ≤ N} log p / p`, with an absolute `C`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L259-L269
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L259-L269

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_log_div_prime_ge :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.log N - C ≤ ∑ p ∈ primesLE N, Real.log p / p := by sorry
