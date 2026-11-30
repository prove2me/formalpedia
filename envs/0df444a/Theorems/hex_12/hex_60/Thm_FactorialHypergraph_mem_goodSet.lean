-- Prove2me | Theorems.hex_12.hex_60.Thm_FactorialHypergraph_mem_goodSet
-- name    : FactorialHypergraph.mem_goodSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:33:11.551224+00:00
-- url     : https://prove2.me/theorems/126099ed-9039-4b09-aa92-514fcbc39ea2
-- title:
--   Factorial Hypergraph: mem good Set
-- statement:
--   The Factorial Hypergraph construction uses the mem good Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L97-L102
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L97-L102

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.mem_goodSet {L n : ℕ} :
    n ∈ goodSet L ↔
      (2 * L.factorial < n ∧ n ≤ (L + 1).factorial) ∧
      IsRough L n ∧
      ∀ k, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial := by sorry
