-- Prove2me | Theorems.hex_01.hex_b3.Thm_FactorialHypergraph_sieve_product_nonneg
-- name    : FactorialHypergraph.sieve_product_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:43.874804+00:00
-- url     : https://prove2.me/theorems/01b36cd2-7427-41b8-8295-1ff3567d4e19
-- title:
--   Factorial Hypergraph: sieve product nonneg
-- statement:
--   `V = ∏_{ℓ ∈ P} (1 - rho ℓ / ℓ)` is nonnegative (indeed each factor is `≥ ε > 0`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L246-L251
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L246-L251

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sieve_product_nonneg {P : Finset ℕ} {rho : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ ℓ ∈ P, rho ℓ / (ℓ : ℝ) ≤ 1 - ε) :
    0 ≤ ∏ ℓ ∈ P, (1 - rho ℓ / (ℓ : ℝ)) := by sorry
