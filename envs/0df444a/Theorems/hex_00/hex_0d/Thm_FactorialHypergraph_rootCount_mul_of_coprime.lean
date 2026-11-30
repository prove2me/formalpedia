-- Prove2me | Theorems.hex_00.hex_0d.Thm_FactorialHypergraph_rootCount_mul_of_coprime
-- name    : FactorialHypergraph.rootCount_mul_of_coprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:20.459053+00:00
-- url     : https://prove2.me/theorems/000df9c7-c279-5774-b4c9-6e55588ad4f5
-- title:
--   Factorial Hypergraph: root Count mul of coprime
-- statement:
--   **Multiplicativity of the root count** (Chinese remainder theorem).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L46-L82
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L46-L82

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    rootCount (m * n) = rootCount m * rootCount n := by sorry
