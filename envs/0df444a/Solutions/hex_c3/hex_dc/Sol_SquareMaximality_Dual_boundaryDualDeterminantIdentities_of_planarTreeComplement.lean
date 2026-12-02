-- Prove2me | solution 1 for SquareMaximality.Dual.boundaryDualDeterminantIdentities_of_planarTreeComplement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:00:02.186917+00:00
-- url     : https://prove2.me/submissions/81ed94d8-2f32-4969-8100-03103f4c576c

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_7a.hex_32.Thm_SquareMaximality_Dual_rectangleDet_of_treeEquiv
import Theorems.hex_6f.hex_98.Thm_SquareMaximality_Dual_vacancyDet_of_treeEquiv_and_contraction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexFintype
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexDecidableEq
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (R S : ℕ) (A : Finset Point)
    (p : BoundaryPlanarTreeComplement R S A) :
    Boundary.DeterminantSeries.BoundaryDualDeterminantIdentities R S A where
  rectangleDet := rectangleDet_of_treeEquiv hMatrixTree R S
    p.rectangleTreeEquiv
  vacancyDet := vacancyDet_of_treeEquiv_and_contraction hMatrixTree R S A
    p.vacancyTreeEquiv p.contraction
end SquareMaximality.Dual
