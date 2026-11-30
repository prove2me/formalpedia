-- Prove2me | Theorems.hex_0c.hex_a0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollarAssignmentCompose_combinedAssignment_horizontalVertexFixed
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedAssignment_horizontalVertexFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:54.865185+00:00
-- url     : https://prove2.me/theorems/0ca08243-c2be-5c82-b5f6-b9e30ebe1069
-- title:
--   Explicit Affine Relative Collar Assignment Compose: combined Assignment horizontal Vertex Fixed
-- statement:
--   Composition preserves the external horizontal endpoint values.  Only the lower values of the
--   left assignment and the upper values of the right assignment are needed; the common seam is
--   handled separately by `SeamCompatible`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentCompose.lean#L350-L400
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentCompose.lean#L350-L400

import Definitions.hex_31.hex_c1.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarCompose
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ Nmid N₁ M₀ M₁ L₀ L₁ : Nat}
variable {hp : Nat.Prime p}
variable
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedAssignment_horizontalVertexFixed
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    (EC : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level Nmid M₀ L₀)
    (ED : EndpointIdentifiedRelativeAffineCollar hp
      Nmid A₁.toRegularApproximation.level M₁ L₁)
    (a : Assignment hp EC.cells)
    (b : Assignment hp ED.cells)
    (hseam : SeamCompatible EC.cells ED.cells
      (vectorValue hp EC.cells a) (vectorValue hp ED.cells b))
    (hlower : ∀ s : EC.cells.VertexSlot,
      (EC.cells.slotPoint s).time.1 = 0 →
        vectorValue hp EC.cells a (sampleVertex hp EC.cells s) =
          A₀.toRegularApproximation.map (EC.cells.slotPoint s).spatial)
    (hupper : ∀ s : ED.cells.VertexSlot,
      (ED.cells.slotPoint s).time.1 = 1 →
        vectorValue hp ED.cells b (sampleVertex hp ED.cells s) =
          A₁.toRegularApproximation.map (ED.cells.slotPoint s).spatial) :
    HorizontalVertexFixed hp A₀ A₁ (endpointIdentifiedCollar EC ED)
      (combinedAssignment EC.cells ED.cells a b hseam) := by sorry
