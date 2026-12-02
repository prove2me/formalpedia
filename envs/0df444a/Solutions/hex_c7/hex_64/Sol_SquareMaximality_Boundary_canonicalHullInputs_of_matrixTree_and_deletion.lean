-- Prove2me | solution 1 for SquareMaximality.Boundary.canonicalHullInputs_of_matrixTree_and_deletion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:22:31.195457+00:00
-- url     : https://prove2.me/submissions/1bebdea5-5fe4-47e7-a1a7-0a69ed571681

import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Theorems.hex_45.hex_f8.Thm_SquareMaximality_Boundary_BoundaryDeterminantSeriesInputs_log_boundaryFactor
import Theorems.hex_9e.hex_de.Thm_SquareMaximality_Boundary_DeterminantSeries_RefinedBoundaryDeterminantSeriesInputs_toBoundaryDeterminantSeriesInputs
import Theorems.hex_89.hex_46.Thm_SquareMaximality_Boundary_SpectralBound_toBoundaryDeterminantSeriesInputs
import Theorems.hex_66.hex_bc.Thm_SquareMaximality_ClosedWalk_hasSum_evenClosedWordTerm
import Theorems.hex_53.hex_bf.Thm_SquareMaximality_Dual_CanonicalVacancyDeletionTreeEquivs_interiorPlanarDuality
import Theorems.hex_c3.hex_dc.Thm_SquareMaximality_Dual_boundaryDualDeterminantIdentities_of_planarTreeComplement
import Theorems.hex_99.hex_bf.Thm_SquareMaximality_Dual_canonicalFactorBounds_of_interiorEvents
import Theorems.hex_9b.hex_eb.Thm_SquareMaximality_Dual_canonicalFactorEstimates_of_forestEvents
import Theorems.hex_39.hex_93.Thm_SquareMaximality_Dual_halfPlaneTwoForestResistanceBound_squareLatticeEntropy
import Theorems.hex_08.hex_4b.Thm_SquareMaximality_Dual_interiorDeletionConnected_of_hull
import Theorems.hex_25.hex_39.Thm_SquareMaximality_Dual_tappSquareFamilyLowerBound_of_halfPlaneTwoForestResistance
import Theorems.hex_d6.hex_84.Thm_SquareMaximality_Multigraph_LabeledMultigraph_TransferCurrentDeterminantInput_forestBlockNegativeCorrelation


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (hDeletion : CanonicalVacancyDeletionInput) :
    CanonicalHullInputs squareLatticeEntropy := by
  intro A R S hR hS hconn hHull
  let d := Classical.choice (hDeletion hR hS hconn hHull)
  let events := d.canonicalForestEvents hR hS
  let dualDeterminants :=
    Dual.boundaryDualDeterminantIdentities_of_planarTreeComplement
      hMatrixTree R S A
        (Dual.canonicalBoundaryPlanarTreeComplement hR hS hHull hconn)
  let series := SpectralBound.toBoundaryDeterminantSeriesInputs
    dualDeterminants ClosedWalk.hasSum_evenClosedWordTerm
  let boundary := series.log_boundaryFactor hHull hconn
  let tapp : Dual.TappSquareFamilyLowerBound squareLatticeEntropy :=
    Dual.tappSquareFamilyLowerBound_of_halfPlaneTwoForestResistance
    (Dual.halfPlaneTwoForestResistanceBound_squareLatticeEntropy hMatrixTree)
  let factors := Dual.canonicalFactorBounds_of_interiorEvents boundary
    (fun i => Dual.canonicalInteriorEventCertificate_of_tapp i tapp
      (Dual.interiorDeletionConnected_of_hull hHull hconn i)
      (d.interiorPlanarDuality hR hS i))
  let transferCurrent :=
    Dual.rectangleDualSuccTransferCurrentDeterminantInput hMatrixTree R S
  exact ⟨Dual.canonicalFactorEstimates_of_forestEvents hconn events
    transferCurrent.forestBlockNegativeCorrelation factors⟩
end SquareMaximality.Boundary
