-- Prove2me | Theorems.hex_48.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMultiplicity_pos_iff
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMultiplicity_pos_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:54.714547+00:00
-- url     : https://prove2.me/theorems/4828cede-0d9e-54ca-9d38-5007c3055f64
-- title:
--   Labeled Multigraph: adjacency Multiplicity pos iff
-- statement:
--   The Labeled Multigraph construction uses the adjacency Multiplicity pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L81-L86
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L81-L86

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMultiplicity_pos_iff [Finite E] (u v : V) :
    0 < G.adjacencyMultiplicity u v ↔ u ≠ v ∧ ∃ e, G.IsLink e u v := by sorry
