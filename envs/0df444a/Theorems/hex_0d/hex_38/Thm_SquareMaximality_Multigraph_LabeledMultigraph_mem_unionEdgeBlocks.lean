-- Prove2me | Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:18.361144+00:00
-- url     : https://prove2.me/theorems/0d381566-e3d5-5f1f-8e51-df8c79eed81b
-- title:
--   Labeled Multigraph: mem union Edge Blocks
-- statement:
--   The Labeled Multigraph construction uses the mem union Edge Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean#L105-L109
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean#L105-L109

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
omit [Fintype E]

theorem SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks {ι : Type*} [Fintype ι]
    {F : ι → Finset E} {e : E} :
    e ∈ unionEdgeBlocks F ↔ ∃ i, e ∈ F i := by sorry
