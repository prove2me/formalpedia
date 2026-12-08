-- Prove2me | solution 2 for SphereOddDegree.smallChainsInclusion_boundary_compatible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:36:33.261292+00:00
-- url     : https://prove2.me/submissions/497609f7-2fdd-4866-87be-da833a56621b

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
theorem solution
    {𝒰 : OpenCoverData X} (n : ℕ) (c : smallChainSubmodule R X 𝒰 (n + 1)) :
    ((smallChainsInclusion R X 𝒰).f n).hom ((smallBoundary R X 𝒰 n).hom c)
      = (singularBoundary R X n).hom
          (((smallChainsInclusion R X 𝒰).f (n + 1)).hom c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
