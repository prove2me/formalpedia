-- Prove2me | Theorems.hex_14.hex_8c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ChartMapCollarRepresentation_lower_boundary_represents_base
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.lower_boundary_represents_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:51.536864+00:00
-- url     : https://prove2.me/theorems/148ce134-b2f3-57d1-b9ac-ddf2f966f3ba
-- title:
--   Chart Map Collar Representation: lower boundary represents base
-- statement:
--   When the lower endpoint of a chart homotopy is a refinement of a base chart map, the complete
--   lower prism boundary represents that base map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L286-L316
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L286-L316

import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
variable {p N A B M L : Nat}
variable {hp : Nat.Prime p}
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SubdivisionPrismCharts
open CompatibleRefinedChartHomotopyPrism

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.lower_boundary_represents_base
    (hp : Nat.Prime p) {N0 d : Nat}
    (K : ChartMap hp N0) {K1 : ChartMap hp (N0 + d)}
    (J : ChartHomotopy hp (N0 + d) (K.refine d) K1)
    (L : Nat) :
    RepresentsAtTime
      (RelativeCollarMiddlePrism.cellSystem hp (N0 + d) L) K
      (vectorValue hp (RelativeCollarMiddlePrism.cellSystem hp (N0 + d) L)
        (CompatibleRefinedChartHomotopyPrism.assignment hp J L)) 0 := by sorry
