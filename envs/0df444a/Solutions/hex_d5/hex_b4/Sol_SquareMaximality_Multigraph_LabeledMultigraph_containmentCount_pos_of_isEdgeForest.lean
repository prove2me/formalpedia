-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_pos_of_isEdgeForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:28:49.868395+00:00
-- url     : https://prove2.me/submissions/e9d60dc0-2561-4a70-b31c-6743ffccc5ad

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution {F : Finset E}
    (hF : G.IsEdgeForest F) : 0 < G.containmentCount F := by
  classical
  rcases hF with ⟨T, hT⟩
  apply Finset.card_pos.mpr
  refine ⟨T, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
end SquareMaximality.Multigraph.LabeledMultigraph
