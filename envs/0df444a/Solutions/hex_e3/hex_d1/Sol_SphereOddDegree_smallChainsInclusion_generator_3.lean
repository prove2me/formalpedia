-- Prove2me | solution 3 for SphereOddDegree.smallChainsInclusion_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:23:31.710863+00:00
-- url     : https://prove2.me/submissions/63eedd43-892e-4779-9c14-915ec9b3be81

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
  | (try unfold smallChainsInclusion; try unfold smallGenerator; try unfold chainGenerator; first | rfl | omega | ring | norm_num | simp_all | grind)
