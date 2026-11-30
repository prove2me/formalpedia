-- Prove2me | Theorems.hex_01.hex_ab.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_map_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_map_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:01:41.255673+00:00
-- url     : https://prove2.me/theorems/01ab23fd-2211-507d-8d0e-32648d695099
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Chain Map map generator
-- statement:
--   **Generator formula for the subdivision chain map.** On a basis generator
--   `[σ]` the chain map returns the signed subdivision sum
--   `barycentricSubdivisionGenerator R X n σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainMap.lean#L63-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainMap.lean#L63-L67

import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
import Mathlib
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_map_generator
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    ((barycentricSubdivisionChainMap R X).f n).hom (chainGenerator R X n σ)
      = barycentricSubdivisionGenerator R X n σ := by sorry
