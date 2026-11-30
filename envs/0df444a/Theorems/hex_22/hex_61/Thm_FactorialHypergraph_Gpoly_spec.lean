-- Prove2me | Theorems.hex_22.hex_61.Thm_FactorialHypergraph_Gpoly_spec
-- name    : FactorialHypergraph.Gpoly_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:25:16.649051+00:00
-- url     : https://prove2.me/theorems/2261b920-a8ed-5f31-8023-566998c9eb23
-- title:
--   Factorial Hypergraph: Gpoly spec
-- statement:
--   `m · G(t) = f(a + m t)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L51-L53
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L51-L53

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.Gpoly_spec {m a : ℕ} (hdvd : m ∣ fq a) (t : ℕ) :
    m * Gpoly m a t = fq (a + m * t) := by sorry
