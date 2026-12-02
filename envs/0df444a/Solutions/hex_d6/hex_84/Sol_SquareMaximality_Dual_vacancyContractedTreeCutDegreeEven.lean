-- Prove2me | solution 1 for SquareMaximality.Dual.vacancyContractedTreeCutDegreeEven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:00.71953+00:00
-- url     : https://prove2.me/submissions/75833e54-5316-4b8a-ac75-21141a0af631

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Theorems.hex_33.hex_b7.Thm_SquareMaximality_Dual_selectedCutLabels_card_even
import Theorems.hex_33.hex_aa.Thm_SquareMaximality_Dual_rectangleDual_not_isLoop


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree)
    (C : Set {p : Point // p ∈ D})
    (hcutSubset : ∀ p : (inducedGrid D).edgeSet,
      sym2CrossesSet C p.1 →
        p ∈ vacancyContractedTreeDeletionEdges hR hS hD hdelete T)
    (c : ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
      (vacancyDualEdges X : Set (RectangleEdge (R + 1) (S + 1)))).ConnectedComponent) :
    Even (Nat.card (SelectedIncidentLabels
      ((rectangleDual (R + 1) (S + 1)).contract (vacancyDualEdges X))
      (vacancyContractedTreeCutLabels hR hS hD hdelete T C) c)) := by
  rw [Nat.card_congr
    (vacancyContractedTreeCutIncidentEquivFullCut
      hR hS hD hdelete T C hcutSubset c)]
  rw [Nat.card_eq_finsetCard]
  apply selectedCutLabels_card_even
  · intro e _
    exact rectangleDual_not_isLoop (by omega) (by omega) e
  · exact (rectangleDual_primalCutBoundaryEven hR hS)
      (vacancyDeletionToPrimal hD '' C)
end SquareMaximality.Dual
