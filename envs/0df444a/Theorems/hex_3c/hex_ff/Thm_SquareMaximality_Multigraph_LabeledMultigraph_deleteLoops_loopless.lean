-- Prove2me | Theorems.hex_3c.hex_ff.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_loopless
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_loopless
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:21.834617+00:00
-- url     : https://prove2.me/theorems/3cffb09b-5408-553b-bff2-f4ba918bdc95
-- title:
--   Labeled Multigraph: delete Loops loopless
-- statement:
--   The Labeled Multigraph construction uses the delete Loops loopless property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L85-L86
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L85-L86

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_loopless (e : G.NonLoopEdge) : ¬G.deleteLoops.IsLoop e := by sorry
