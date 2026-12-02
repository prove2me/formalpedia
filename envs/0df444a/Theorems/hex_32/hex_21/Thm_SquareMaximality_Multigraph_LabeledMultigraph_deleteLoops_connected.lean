-- Prove2me | Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:06.361874+00:00
-- url     : https://prove2.me/theorems/32217c1a-0f30-5d5f-8922-69fbf14b7ca2
-- title:
--   Labeled Multigraph: delete Loops connected
-- statement:
--   The Labeled Multigraph construction uses the delete Loops connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L170-L171
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L170-L171

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected : G.deleteLoops.Connected ↔ G.Connected := by sorry
