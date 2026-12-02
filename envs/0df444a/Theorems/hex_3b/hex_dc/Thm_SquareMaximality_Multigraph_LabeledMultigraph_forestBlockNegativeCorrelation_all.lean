-- Prove2me | Theorems.hex_3b.hex_dc.Thm_SquareMaximality_Multigraph_LabeledMultigraph_forestBlockNegativeCorrelation_all
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.forestBlockNegativeCorrelation_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:01.969292+00:00
-- url     : https://prove2.me/theorems/3bdc1184-4693-5130-93c7-5689e503b636
-- title:
--   Labeled Multigraph: forest Block Negative Correlation all
-- statement:
--   Forest negative correlation, including the zero-block case omitted in the
--   paper's invocation.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean#L123-L141
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean#L123-L141

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]

theorem SquareMaximality.Multigraph.LabeledMultigraph.forestBlockNegativeCorrelation_all
    (hG : 0 < G.spanningTreeCount)
    (hneg : G.ForestBlockNegativeCorrelation)
    {ι : Type} [Fintype ι] (F : ι → Finset E)
    (hdisj : Pairwise (fun i j => Disjoint (F i) (F j)))
    (hforest : G.IsEdgeForest (unionEdgeBlocks F)) :
    G.containmentRatio (unionEdgeBlocks F) ≤
      ∏ i, G.containmentRatio (F i) := by sorry
