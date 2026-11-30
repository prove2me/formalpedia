-- Prove2me | Theorems.hex_1a.hex_08.Thm_SphereOddDegree_AffineBarycentricSubdivision_boundary_barycentricSubdivision_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.boundary_barycentricSubdivision_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:50.729641+00:00
-- url     : https://prove2.me/theorems/1a08967b-65b4-5fc3-b570-3ae86e4686b4
-- title:
--   Affine Barycentric Subdivision: boundary barycentric Subdivision generator
-- statement:
--   **Boundary commutation on a generator (chain-map form).**
--   On a basis generator `[σ]`, the singular boundary of its subdivision equals the
--   subdivision of its boundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryChainMap.lean#L43-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryChainMap.lean#L43-L52

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Mathlib
import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.boundary_barycentricSubdivision_generator
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionLinearMap R X (n + 1)).hom (chainGenerator R X (n + 1) σ))
      =
    (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) := by sorry
