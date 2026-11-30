-- Prove2me | Theorems.hex_22.hex_23.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollarAssignmentReverse_localVertexMap_reverseAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.localVertexMap_reverseAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:31.54228+00:00
-- url     : https://prove2.me/theorems/222398ce-ae3c-5b7c-98db-1e55bf10f926
-- title:
--   Explicit Affine Relative Collar Assignment Reverse: local Vertex Map reverse Assignment
-- statement:
--   Reversal does not change any local target vertex value.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentReverse.lean#L115-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentReverse.lean#L115-L119

import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_23.hex_d6.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarReverse
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ N₁ M L : Nat}
variable {hp : Nat.Prime p}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.localVertexMap_reverseAssignment
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C) (q : C.Cell) :
    localVertexMap hp (reverseCells C) (reverseAssignment C a) q =
      localVertexMap hp C a q := by sorry
