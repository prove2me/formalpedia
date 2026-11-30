-- Prove2me | Theorems.hex_1b.hex_83.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRelativeMesh_fineFullCollarConstruction_of_referenceControl
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.fineFullCollarConstruction_of_referenceControl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:32.925165+00:00
-- url     : https://prove2.me/theorems/1b83e60e-d738-555d-8c68-8bff22e50a13
-- title:
--   Stable Full Collar Relative Mesh: fine Full Collar Construction of reference Control
-- statement:
--   Cellwise reference control is sufficient for the original item-4 proposition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRelativeMesh.lean#L329-L333
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRelativeMesh.lean#L329-L333

import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
import Definitions.hex_f5.hex_a4.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRelativeMesh
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open AffinePositiveRayBoundary
open StablePatchedHomotopyBoundary
open StablePatchedHomotopyFineMargin
open StableFullCollarOriginMargin
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.fineFullCollarConstruction_of_referenceControl
    (HR : FineFullCollarReferenceControlConstructionTheorem) :
    FineFullCollarConstructionTheorem := by sorry
