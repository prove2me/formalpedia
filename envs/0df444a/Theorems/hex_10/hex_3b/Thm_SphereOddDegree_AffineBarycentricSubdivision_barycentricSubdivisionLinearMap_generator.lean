-- Prove2me | Theorems.hex_10.hex_3b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:37:08.536577+00:00
-- url     : https://prove2.me/theorems/103bd939-c2d8-5f83-9971-9900d7072db3
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Linear Map generator
-- statement:
--   The degree-wise subdivision operator has the prescribed value on basis
--   simplices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L149-L159
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L149-L159

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_generator (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ)
      = barycentricSubdivisionGenerator R X n σ := by sorry
