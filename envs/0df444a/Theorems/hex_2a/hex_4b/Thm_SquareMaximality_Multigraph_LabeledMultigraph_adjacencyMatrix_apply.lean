-- Prove2me | Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:56.448336+00:00
-- url     : https://prove2.me/theorems/2a4b0e3a-c147-5ce1-8cf0-14365bd8fc3b
-- title:
--   Labeled Multigraph: adjacency Matrix apply
-- statement:
--   The Labeled Multigraph construction uses the adjacency Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L116-L118
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L116-L118

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex

theorem SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply [Finite E] (u v : V) :
    G.adjacencyMatrix u v = G.adjacencyMultiplicity u v := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
