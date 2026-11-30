-- Prove2me | Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:46.775805+00:00
-- url     : https://prove2.me/theorems/2a484062-9013-52fd-8510-9e0dc46d7065
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Chain Map f n
-- statement:
--   **Degree-wise component of the subdivision chain map.** In degree `n` the
--   chain map is exactly the previously defined degree-wise operator.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainMap.lean#L55-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainMap.lean#L55-L58

import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
import Mathlib
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    (barycentricSubdivisionChainMap R X).f n = barycentricSubdivisionLinearMap R X n := by sorry

attribute [defeq] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
