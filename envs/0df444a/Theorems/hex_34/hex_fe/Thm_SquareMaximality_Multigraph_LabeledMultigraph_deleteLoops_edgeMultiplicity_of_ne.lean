-- Prove2me | Theorems.hex_34.hex_fe.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_edgeMultiplicity_of_ne
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_edgeMultiplicity_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:29.283211+00:00
-- url     : https://prove2.me/theorems/34fe6cee-83e4-543d-95e8-99c9ad97b0fa
-- title:
--   Labeled Multigraph: delete Loops edge Multiplicity of ne
-- statement:
--   The Labeled Multigraph construction uses the delete Loops edge Multiplicity of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L97-L100
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L97-L100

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_edgeMultiplicity_of_ne [Finite E] {u v : V} (h : u ≠ v) :
    G.deleteLoops.edgeMultiplicity u v = G.edgeMultiplicity u v := by sorry
