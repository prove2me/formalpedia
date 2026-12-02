-- Prove2me | Theorems.hex_48.hex_04.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isLoop_iff_exists_isLoopAt
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.isLoop_iff_exists_isLoopAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:17.792156+00:00
-- url     : https://prove2.me/theorems/480470a0-2984-5d0d-b83b-945a635c751c
-- title:
--   Labeled Multigraph: is Loop iff exists is Loop At
-- statement:
--   The Labeled Multigraph construction uses the is Loop iff exists is Loop At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L48-L58
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L48-L58

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.isLoop_iff_exists_isLoopAt (e : E) : G.IsLoop e ↔ ∃ v, G.IsLoopAt e v := by sorry
