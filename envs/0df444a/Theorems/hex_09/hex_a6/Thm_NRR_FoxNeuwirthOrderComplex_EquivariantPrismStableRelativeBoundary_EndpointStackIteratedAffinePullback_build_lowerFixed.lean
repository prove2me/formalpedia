-- Prove2me | Theorems.hex_09.hex_a6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackIteratedAffinePullback_build_lowerFixed
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback.build_lowerFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:56:50.40241+00:00
-- url     : https://prove2.me/theorems/09a6eb6a-c1d3-5cfb-b09c-72031adb1efc
-- title:
--   Endpoint Stack Iterated Affine Pullback: build lower Fixed
-- statement:
--   A built stack starts at the exact stable endpoint samples.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackIteratedAffinePullback.lean#L238-L248
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackIteratedAffinePullback.lean#L238-L248

import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
import Definitions.hex_03.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionEndpointCollar
import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open ChartMapCollarRepresentation
open RelativeSubdivisionEndpointCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.Polynomials
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback.build_lowerFixed
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F) (k : Nat) :
    ∀ s : (positiveWitness hp A.level k).collar.cells.VertexSlot,
      ((positiveWitness hp A.level k).collar.cells.slotPoint s).time.1 = 0 →
        vectorValue hp (positiveWitness hp A.level k).collar.cells
            (build hp A k).assignment
            (sampleVertex hp (positiveWitness hp A.level k).collar.cells s) =
          A.map ((positiveWitness hp A.level k).collar.cells.slotPoint s).spatial := by sorry
