-- Prove2me | Theorems.hex_2b.hex_16.Thm_SquareMaximality_Dual_vacancyPrimalComplementGraph_le
-- name    : SquareMaximality.Dual.vacancyPrimalComplementGraph_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:40.888185+00:00
-- url     : https://prove2.me/theorems/2b1663d5-d682-5bc9-b50e-41a85ce4d75d
-- title:
--   Dual: vacancy Primal Complement Graph le
-- statement:
--   The generic primal complement is a subgraph of the retained induced
--   grid.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5166-L5185
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5166-L5185

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.vacancyPrimalComplementGraph_le
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    vacancyPrimalComplementGraph hR hS hD hdelete T ≤ inducedGrid D := by sorry
