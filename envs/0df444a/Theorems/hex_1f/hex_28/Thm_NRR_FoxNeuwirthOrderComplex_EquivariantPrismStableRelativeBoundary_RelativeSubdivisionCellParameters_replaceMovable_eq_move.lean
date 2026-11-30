-- Prove2me | Theorems.hex_1f.hex_28.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionCellParameters_replaceMovable_eq_move
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.replaceMovable_eq_move
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:28.22541+00:00
-- url     : https://prove2.me/theorems/1f288186-b712-51b2-bf92-91d2ebc074d6
-- title:
--   Relative Subdivision Cell Parameters: replace Movable eq move
-- statement:
--   Relative replacement takes the prescribed value on every movable parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L391-L395
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L391-L395

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_24.hex_03.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCellParameters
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.replaceMovable_eq_move
    (base : Assignment hp B) (move : MovableParameter hp B → Real)
    (q : MovableParameter hp B) :
    replaceMovable hp B base move q.1 = move q := by sorry
