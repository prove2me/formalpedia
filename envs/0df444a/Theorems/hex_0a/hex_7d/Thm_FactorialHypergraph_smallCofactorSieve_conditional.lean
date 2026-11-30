-- Prove2me | Theorems.hex_0a.hex_7d.Thm_FactorialHypergraph_smallCofactorSieve_conditional
-- name    : FactorialHypergraph.smallCofactorSieve_conditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:24:00.573277+00:00
-- url     : https://prove2.me/theorems/0a7d8622-7efe-569c-b2d5-d331ec7eb1d3
-- title:
--   Factorial Hypergraph: small Cofactor Sieve conditional
-- statement:
--   **(A3), CONDITIONAL** on the dimension-one upper-bound sieve, and on nothing else.
--   The statement is the field `AnalyticInputs.smallCofactorSieve`, verbatim.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Assembly.lean#L44-L49
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Assembly.lean#L44-L49

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.smallCofactorSieve_conditional (hs : UpperBoundSieveDimOne) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2) := by sorry
