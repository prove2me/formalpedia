-- Prove2me | solution 2 for SphereOddDegree.smallChainsInclusion_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:33:35.962003+00:00
-- url     : https://prove2.me/submissions/f4973986-513a-4755-9899-3a74934f1495

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
theorem solution {𝒰 : OpenCoverData X} {n : ℕ}
    (σ : singularSimplices X n) (hσ : IsSmallSimplex 𝒰 σ) :
    ((smallChainsInclusion R X 𝒰).f n).hom (smallGenerator σ hσ)
      = chainGenerator R X n σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
