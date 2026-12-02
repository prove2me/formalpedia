-- Prove2me | Theorems.hex_1e.hex_1b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_IsSpanningTree_vertex_nonempty
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree.vertex_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:29.994855+00:00
-- url     : https://prove2.me/theorems/1e1bbd32-a5d0-5bc0-9da4-3aabe12c4bcc
-- title:
--   Is Spanning Tree: vertex nonempty
-- statement:
--   The Is Spanning Tree construction uses the vertex nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean#L81-L84
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean#L81-L84

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
open SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree
variable [Fintype V] {G : LabeledMultigraph V E} {F : Finset E}

theorem SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree.vertex_nonempty (hF : G.IsSpanningTree F) : Nonempty V := by sorry
