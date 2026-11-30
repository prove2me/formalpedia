-- Prove2me | Theorems.hex_0f.hex_5f.Thm_FactorialHypergraph_abs_U_le
-- name    : FactorialHypergraph.abs_U_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:19.609342+00:00
-- url     : https://prove2.me/theorems/0f5f19ca-11a3-56b3-8e43-37f736da2555
-- title:
--   Factorial Hypergraph: abs U le
-- statement:
--   **Mertens' theorem for `χ₅`, von Mangoldt form.**  The twisted sums
--   `∑_{n ≤ N} χ₅(n) Λ(n)/n` are bounded uniformly in `N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L221-L304
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L221-L304

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_U_le (N : ℕ) : |U N| ≤ 12 * (2 + 2 * (Real.log 4 + 4)) := by sorry
