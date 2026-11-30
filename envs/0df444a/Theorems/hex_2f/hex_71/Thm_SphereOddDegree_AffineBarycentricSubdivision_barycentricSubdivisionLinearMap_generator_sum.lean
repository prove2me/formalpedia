-- Prove2me | Theorems.hex_2f.hex_71.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator_sum
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_generator_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:06.035779+00:00
-- url     : https://prove2.me/theorems/2f717a53-a5e6-503b-b8b0-06b3945c3d6e
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Linear Map generator sum
-- statement:
--   Expanding the value of the degree-wise operator on a basis simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L175-L181
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L175-L181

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

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_generator_sum (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ)
      = ∑ π : Equiv.Perm (Fin (n + 1)),
          permSignCoeff R π • chainGenerator R X n (barycentricSubdivSimplex X n π σ) := by sorry
