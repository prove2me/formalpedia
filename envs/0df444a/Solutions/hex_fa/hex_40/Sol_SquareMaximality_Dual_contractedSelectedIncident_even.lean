-- Prove2me | solution 1 for SquareMaximality.Dual.contractedSelectedIncident_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:17.268814+00:00
-- url     : https://prove2.me/submissions/3c450bbc-69bd-4f52-b376-a2e7329b715a

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Theorems.hex_33.hex_b7.Thm_SquareMaximality_Dual_selectedCutLabels_card_even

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
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (H : LabeledMultigraph V E) (D B : Finset E)
    (hloop : ∀ e ∈ B, ¬H.IsLoop e)
    (heven : ∀ v, Even (Nat.card (SelectedIncidentLabels H B v)))
    (hsurvive : ∀ e ∈ B, ¬(H.contractWithLoops D).IsLoop e)
    (c : (H.simpleGraphOn (D : Set E)).ConnectedComponent) :
    Even (Nat.card (SelectedIncidentLabels (H.contract D)
      (contractedSelectedLabelsOfSurvive H D B hsurvive) c)) := by
  rw [Nat.card_congr
    (contractedSelectedIncidentEquivOriginalCut H D B hsurvive c)]
  rw [Nat.card_eq_finsetCard]
  exact selectedCutLabels_card_even H B c.supp hloop heven
end SquareMaximality.Dual
