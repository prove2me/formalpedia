-- Prove2me | Theorems.hex_23.hex_d7.Thm_SquareMaximality_Multigraph_LabeledMultigraph_edgeMultiplicity_comm
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.edgeMultiplicity_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:25.995239+00:00
-- url     : https://prove2.me/theorems/23d773fd-60cf-5b3e-9f18-a20f747fc149
-- title:
--   Labeled Multigraph: edge Multiplicity comm
-- statement:
--   The Labeled Multigraph construction uses the edge Multiplicity comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L44-L47
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L44-L47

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.edgeMultiplicity_comm [Finite E] (u v : V) :
    G.edgeMultiplicity u v = G.edgeMultiplicity v u := by sorry
