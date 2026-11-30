-- Prove2me | Theorems.hex_18.hex_d7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivision_relativeStableCollarExistence_of_construction
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.relativeStableCollarExistence_of_construction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:51.367885+00:00
-- url     : https://prove2.me/theorems/18d75bc7-815f-5d02-860a-df17604e15bd
-- title:
--   Stable Collar Relative Subdivision: relative Stable Collar Existence of construction
-- statement:
--   The concrete geometric construction package implies the stable-collar existence theorem.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivision.lean#L441-L445
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivision.lean#L441-L445

import Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
set_option autoImplicit true
open NRR
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open FoxNeuwirthOrderComplex
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision
open EquivariantCoordinateHomotopy
open RefinedAffineMap
variable {p : Nat}
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.relativeStableCollarExistence_of_construction
    (HC : RelativeStableCollarConstructionTheorem) :
    RelativeStableCollarExistenceTheorem := by sorry
