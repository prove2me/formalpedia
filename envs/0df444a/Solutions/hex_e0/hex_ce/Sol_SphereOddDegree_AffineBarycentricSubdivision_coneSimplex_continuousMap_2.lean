-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.coneSimplex_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:56:39.708148+00:00
-- url     : https://prove2.me/submissions/ad13d6ff-8dc9-4ae9-bab1-2b8ce915820b

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Mathlib
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    singularSimplexAsContinuousMap (TopCat.of (Delta n)) (k + 1) (coneSimplex n k v σ)
      = affineConeContinuousMap v (singularSimplexAsContinuousMap (TopCat.of (Delta n)) k σ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold singularSimplexAsContinuousMap; try unfold TopCat.of; try unfold Delta; first | fun_prop | continuity | measurability | simp_all | aesop)
