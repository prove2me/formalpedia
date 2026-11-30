-- Prove2me | Theorems.hex_3c.hex_84.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_regular_on_refinement_of_regular
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.regular_on_refinement_of_regular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:37.922966+00:00
-- url     : https://prove2.me/theorems/3c847af6-0886-5d84-9714-abfe077ab8f8
-- title:
--   Refined Affine Map: regular on refinement of regular
-- statement:
--   Any original regular affine deviation map remains regular on every iterated subdivision.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L124-L135
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L124-L135

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.regular_on_refinement_of_regular
    (hp : Nat.Prime p) (N : Nat)
    (F : CoordinateAffineVertexMap p)
    (hF : (F.deviation hp).IsRegular) :
    ∀ q : TopCell hp N,
      determinant hp N (ofCoordinateAffineVertexMap F) q ≠ 0 := by sorry
