-- Prove2me | Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:58.405167+00:00
-- url     : https://prove2.me/theorems/19f87315-7b80-58f2-98f7-004f3da51a77
-- title:
--   Labeled Multigraph: delete Loops degree
-- statement:
--   The Labeled Multigraph construction uses the delete Loops degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L134-L136
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L134-L136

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree [Fintype V] [Finite E] (u : V) :
    G.deleteLoops.degree u = G.degree u := by sorry
