-- Prove2me | solution 1 for SquareMaximality.Boundary.canonicalHullInputs_of_matrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:23:48.707591+00:00
-- url     : https://prove2.me/submissions/ddc49d6e-2c91-485b-815a-50f91e3f15fa

import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Theorems.hex_98.hex_78.Thm_SquareMaximality_Boundary_canonicalVacancyDeletionInput
import Theorems.hex_c7.hex_64.Thm_SquareMaximality_Boundary_canonicalHullInputs_of_matrixTree_and_deletion

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    CanonicalHullInputs squareLatticeEntropy :=
  canonicalHullInputs_of_matrixTree_and_deletion
    hMatrixTree canonicalVacancyDeletionInput
end SquareMaximality.Boundary
