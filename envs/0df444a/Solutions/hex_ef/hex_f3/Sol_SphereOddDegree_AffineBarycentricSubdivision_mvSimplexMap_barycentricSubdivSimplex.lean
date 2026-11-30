-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:25.074127+00:00
-- url     : https://prove2.me/submissions/29ef15b8-7773-4d51-baad-f6958ca68f14

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (σ : singularSimplices X n) :
    mvSimplexMap (barycentricSubdivSimplex X n π σ)
      = (mvSimplexMap σ).comp (affineSubdivContinuousMap n π) := by
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
