-- Prove2me | Theorems.hex_0f.hex_89.Thm_SquareMaximality_Multigraph_LabeledMultigraph_not_isLoop_of_isLink_of_ne
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.not_isLoop_of_isLink_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:15.402364+00:00
-- url     : https://prove2.me/theorems/0f89b545-ee07-5fcb-86e3-dd5d4a5e1479
-- title:
--   Labeled Multigraph: not is Loop of is Link of ne
-- statement:
--   The Labeled Multigraph construction uses the not is Loop of is Link of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L60-L64
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L60-L64

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.not_isLoop_of_isLink_of_ne (h : G.IsLink e u v) (hne : u ≠ v) : ¬G.IsLoop e := by sorry
