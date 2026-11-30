-- Prove2me | Theorems.hex_3b.hex_d9.Thm_FactorialHypergraph_rootCount_prime_pow_le
-- name    : FactorialHypergraph.rootCount_prime_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:05:07.668457+00:00
-- url     : https://prove2.me/theorems/3bd973b2-0e30-5308-afbf-a89e3ee09044
-- title:
--   Factorial Hypergraph: root Count prime pow le
-- statement:
--   **Hensel's step.**  For `p ≠ 5` the number of roots modulo `p^e` is at most the number of
--   roots modulo `p`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L122-L130
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L122-L130

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_prime_pow_le {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (he : 1 ≤ e) :
    rootCount (p ^ e) ≤ rootCount p := by sorry
