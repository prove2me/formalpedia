-- Prove2me | Theorems.hex_12.hex_6a.Thm_FactorialHypergraph_rootCount_prime_pow_le_two
-- name    : FactorialHypergraph.rootCount_prime_pow_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:08:15.0896+00:00
-- url     : https://prove2.me/theorems/126adb5b-952d-4807-810c-b0f10e02cf3b
-- title:
--   Factorial Hypergraph: root Count prime pow le two
-- statement:
--   `R(p^e) ≤ 2` for every prime `p` and every `e ≥ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L133-L141
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L133-L141

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_prime_pow_le_two {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    rootCount (p ^ e) ≤ 2 := by sorry
