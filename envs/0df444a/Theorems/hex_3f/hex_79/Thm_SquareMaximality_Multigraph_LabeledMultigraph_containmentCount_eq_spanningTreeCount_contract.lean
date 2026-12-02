-- Prove2me | Theorems.hex_3f.hex_79.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_eq_spanningTreeCount_contract
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_eq_spanningTreeCount_contract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:46.279063+00:00
-- url     : https://prove2.me/theorems/3f7944f8-7cfc-5b15-8f44-91e526e5a534
-- title:
--   Labeled Multigraph: containment Count eq spanning Tree Count contract
-- statement:
--   Finite contraction identity for a forest event.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/ContractionTrees.lean#L699-L707
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/ContractionTrees.lean#L699-L707

import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqEdge
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqVertex

theorem SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_eq_spanningTreeCount_contract
    [Fintype V] [Fintype E] {F : Finset E} (hF : G.IsEdgeForest F) :
    G.containmentCount F = (G.contract F).spanningTreeCount := by sorry
