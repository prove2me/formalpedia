-- Prove2me | solution 3 for SphereOddDegree.smallChainsInclusion_boundary_compatible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:35:34.685516+00:00
-- url     : https://prove2.me/submissions/d0f230a6-a51a-4fbd-9313-25ede807b241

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold smallChainsInclusion; try unfold smallBoundary; try unfold singularBoundary; first | rfl | omega | ring | norm_num | simp_all | grind)
