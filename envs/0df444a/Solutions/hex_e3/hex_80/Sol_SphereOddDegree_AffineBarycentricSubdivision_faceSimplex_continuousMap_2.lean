-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:26:32.951419+00:00
-- url     : https://prove2.me/submissions/f758c8e7-5065-427c-9698-2364a5c271ee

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
theorem solution (X : TopCat.{0}) (n : ℕ) (k : Fin (n + 2))
    (σ : singularSimplices X (n + 1)) :
    singularSimplexAsContinuousMap X n (AlexanderWhitney.faceSimplex X n k σ)
      = (singularSimplexAsContinuousMap X (n + 1) σ).comp (cofaceTop n k) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold singularSimplexAsContinuousMap; try unfold AlexanderWhitney.faceSimplex; try unfold comp; first | fun_prop | continuity | measurability | simp_all | aesop)
