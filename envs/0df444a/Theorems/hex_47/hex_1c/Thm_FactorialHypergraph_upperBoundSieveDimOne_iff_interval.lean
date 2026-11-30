-- Prove2me | Theorems.hex_47.hex_1c.Thm_FactorialHypergraph_upperBoundSieveDimOne_iff_interval
-- name    : FactorialHypergraph.upperBoundSieveDimOne_iff_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:36.85225+00:00
-- url     : https://prove2.me/theorems/471c2066-3d78-552a-bae5-8b1c7f9a9aa6
-- title:
--   Factorial Hypergraph: upper Bound Sieve Dim One iff interval
-- statement:
--   **The anchored hypothesis carries no strength.**  The interface actually used in the
--   project is *equivalent* to the interface that assumes only the interval (Axiom 2′-shaped)
--   dimension condition.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L179-L195
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L179-L195

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.upperBoundSieveDimOne_iff_interval :
    UpperBoundSieveDimOne ↔ UpperBoundSieveDimOneInterval := by sorry
