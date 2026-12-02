-- Prove2me | Theorems.hex_35.hex_52.Thm_SquareMaximality_Dual_mem_vacancyPrimalComplementGraph_edgeSet
-- name    : SquareMaximality.Dual.mem_vacancyPrimalComplementGraph_edgeSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:36.246002+00:00
-- url     : https://prove2.me/theorems/35521138-fb37-5774-bcf7-03fa1c2988ea
-- title:
--   Dual: mem vacancy Primal Complement Graph edge Set
-- statement:
--   Edge membership in the generic retained primal complement is literal
--   complementation of the mapped contracted-tree labels.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5125-L5162
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5125-L5162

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

theorem SquareMaximality.Dual.mem_vacancyPrimalComplementGraph_edgeSet
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree)
    (p : (inducedGrid D).edgeSet) :
    p.1 ∈ (vacancyPrimalComplementGraph
      hR hS hD hdelete T).edgeSet ↔
      p ∉ vacancyContractedTreeDeletionEdges hR hS hD hdelete T := by sorry
