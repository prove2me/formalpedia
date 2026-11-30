-- Prove2me | solution 1 for SphereOddDegree.aug_natural
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:02.633534+00:00
-- url     : https://prove2.me/submissions/c78e3a5c-8a78-4f6e-9b49-029212d165d5

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
import Theorems.hex_7a.hex_79.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_generator
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_37.hex_62.Thm_SphereOddDegree_aug_generator
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] SphereOddDegree.aug_generator



set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    singularChainMap ℤ f 0 ≫ aug Z = aug Y := by
  apply Limits.colimit.hom_ext
  intro τ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  show (aug Z).hom ((singularChainMap ℤ f 0).hom (chainGenerator ℤ Y 0 τ.as)) = (aug Y).hom (chainGenerator ℤ Y 0 τ.as)
  rw [singularChainMap_generator, aug_generator, aug_generator]
end SphereOddDegree
