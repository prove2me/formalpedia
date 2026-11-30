-- Prove2me | Theorems.hex_05.hex_53.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_add
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:04.266349+00:00
-- url     : https://prove2.me/theorems/0553e41a-8007-55e9-b0de-5ea79dfed02a
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Linear Map add
-- statement:
--   Linearity of the degree-wise subdivision operator, as a concrete formula on
--   vectors in the degree-`n` singular chain group.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L185-L190
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L185-L190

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

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_add (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (c d : singularChainGroup R X n) :
    (barycentricSubdivisionLinearMap R X n).hom (c + d)
      = (barycentricSubdivisionLinearMap R X n).hom c
        + (barycentricSubdivisionLinearMap R X n).hom d := by sorry
