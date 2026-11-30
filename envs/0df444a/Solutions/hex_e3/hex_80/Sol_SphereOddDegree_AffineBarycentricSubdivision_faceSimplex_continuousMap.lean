-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:07:18.749267+00:00
-- url     : https://prove2.me/submissions/1a26865a-069e-47fa-92fe-a91e187f340d

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Theorems.hex_77.hex_b2.Thm_SphereOddDegree_AffineBarycentricSubdivision_toSSetObjEquiv_map_op_naturality
import Theorems.hex_8d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_cofaceTop_eq

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) (k : Fin (n + 2))
    (σ : singularSimplices X (n + 1)) :
    singularSimplexAsContinuousMap X n (AlexanderWhitney.faceSimplex X n k σ)
      = (singularSimplexAsContinuousMap X (n + 1) σ).comp (cofaceTop n k) := by
  rw [singularSimplexAsContinuousMap, singularSimplexAsContinuousMap,
    AlexanderWhitney.faceSimplex,
    toSSetObjEquiv_map_op_naturality X n (n + 1) (SimplexCategory.δ k) σ, cofaceTop_eq]
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
