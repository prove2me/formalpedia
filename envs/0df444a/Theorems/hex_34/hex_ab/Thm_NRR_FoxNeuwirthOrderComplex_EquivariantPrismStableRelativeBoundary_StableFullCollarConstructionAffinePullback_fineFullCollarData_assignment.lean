-- Prove2me | Theorems.hex_34.hex_ab.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarConstructionAffinePullback_fineFullCollarData_assignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback.fineFullCollarData_assignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:01:59.024087+00:00
-- url     : https://prove2.me/theorems/34ab5234-f758-5189-b24f-0fa1f1f23952
-- title:
--   Stable Full Collar Construction Affine Pullback: fine Full Collar Data assignment
-- statement:
--   The Stable Full Collar Construction Affine Pullback construction uses the fine Full Collar Data assignment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarConstructionAffinePullback.lean#L761-L768
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarConstructionAffinePullback.lean#L761-L768

import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Definitions.hex_f5.hex_a4.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRelativeMesh
import Definitions.hex_f5.hex_57.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarComposeDescribed
import Definitions.hex_65.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarConstructionAffinePullback
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollarComposeDescribed
open CompatibleRefinedChartHomotopy
open CompatibleRefinedChartHomotopyPrism
open ChartMapCollarRepresentation
open EndpointStackIteratedAffinePullback
open RelativeSubdivisionEndpointCollar
open RelativeCollarMiddlePrismEndpoints
open StableFullCollarOriginMargin
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback.fineFullCollarData_assignment
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map) :
    (fineFullCollarData hp F0 F1 H A0 A1).assignment =
      fullAssignment hp F0 F1 H A0 A1 (middleRefinement hp F0 F1 H A0 A1) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback.fineFullCollarData_assignment
