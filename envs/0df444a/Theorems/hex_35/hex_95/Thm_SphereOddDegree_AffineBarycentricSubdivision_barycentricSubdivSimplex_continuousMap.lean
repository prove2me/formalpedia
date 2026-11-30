-- Prove2me | Theorems.hex_35.hex_95.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivSimplex_continuousMap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivSimplex_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:25:09.175956+00:00
-- url     : https://prove2.me/theorems/3595ea37-2297-5898-85e5-4f4475889cc5
-- title:
--   Affine Barycentric Subdivision: barycentric Subdiv Simplex continuous Map
-- statement:
--   The barycentric subdivision summand `σ ∘ a_π`, viewed as a continuous map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L138-L143
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L138-L143

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivSimplex_continuousMap (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    singularSimplexAsContinuousMap X n (barycentricSubdivSimplex X n π σ)
      = (singularSimplexAsContinuousMap X n σ).comp (affineSubdivContinuousMap n π) := by sorry
