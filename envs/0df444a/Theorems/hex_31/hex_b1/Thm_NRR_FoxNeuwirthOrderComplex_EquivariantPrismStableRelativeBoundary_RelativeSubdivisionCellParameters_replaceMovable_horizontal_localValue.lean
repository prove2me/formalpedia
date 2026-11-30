-- Prove2me | Theorems.hex_31.hex_b1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionCellParameters_replaceMovable_horizontal_localValue
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.replaceMovable_horizontal_localValue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:30.882335+00:00
-- url     : https://prove2.me/theorems/31b1e31e-4764-553f-bf4f-b45d6e250fc0
-- title:
--   Relative Subdivision Cell Parameters: replace Movable horizontal local Value
-- statement:
--   Replacing movable parameters leaves every horizontal local vertex value unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L485-L493
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L485-L493

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_24.hex_03.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCellParameters
import Theorems.hex_b3.hex_5b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_Parameters_replaceMovable_horizontal_localValue

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open FoxNeuwirthOrderComplex
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open EquivariantPrismVertexParameters
open StableCollarRelativeSubdivision
variable {p : Nat}
variable (hp : Nat.Prime p) {n : Nat}
variable (B : RelativeSubdivisionBoundary (ZMod p) (RelativeCylinder p) n)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.replaceMovable_horizontal_localValue
    (base : Assignment hp B) (move : MovableParameter hp B → Real)
    (s : VertexSlot hp B) (hs : IsHorizontalPoint (slotPoint hp B s)) :
    vectorValue hp B (replaceMovable hp B base move) (sampleVertex hp B s) =
      vectorValue hp B base (sampleVertex hp B s) := by sorry
