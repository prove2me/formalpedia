-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.containmentRatio_eq_contract_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:31:02.981121+00:00
-- url     : https://prove2.me/submissions/0c1be03f-a20f-4da3-84b1-b613423dd0f3

import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Theorems.hex_3f.hex_79.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_eq_spanningTreeCount_contract

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqEdge
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqVertex
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    [Fintype V] [Fintype E] {F : Finset E} (hF : G.IsEdgeForest F) :
    G.containmentRatio F =
      ((G.contract F).spanningTreeCount : ℝ) / (G.spanningTreeCount : ℝ) := by
  rw [containmentRatio, G.containmentCount_eq_spanningTreeCount_contract hF]
end SquareMaximality.Multigraph.LabeledMultigraph
