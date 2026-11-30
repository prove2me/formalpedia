-- Prove2me | Theorems.hex_2e.hex_05.Thm_FactorialHypergraph_rootCount_eq_factorization_prod
-- name    : FactorialHypergraph.rootCount_eq_factorization_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:09:42.221049+00:00
-- url     : https://prove2.me/theorems/2e0565b6-7bd1-5447-8ee1-55fa00b7400f
-- title:
--   Factorial Hypergraph: root Count eq factorization prod
-- statement:
--   The factorisation of the root count into prime-power contributions.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L170-L172
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L170-L172

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_eq_factorization_prod {m : ℕ} (hm : m ≠ 0) :
    rootCount m = m.factorization.prod (fun p k => rootCount (p ^ k)) := by sorry
