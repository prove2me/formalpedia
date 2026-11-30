-- Prove2me | solution 1 for GlobalTheory.tensorProduct_algEquiv_of_isPullback_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:47:31.667587+00:00
-- url     : https://prove2.me/submissions/2ea50fae-28d8-423f-9000-4df9da968a31

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductAlgEquivOfIsPullbackSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R S B C : Type) [CommRing R] [CommRing S] [CommRing B] [CommRing C] [Algebra R S] [Algebra R B] [Algebra S C] (a : Sp C ⟶ Sp B), IsPullback a (spMap (algebraMap S C)) (spMap (algebraMap R B)) (spMap (algebraMap R S)) → Nonempty ((S ⊗[R] B) ≃ₐ[S] C) := by
  intro R S B C _ _ _ _ _ _ _ a h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective (R := CommRingCat.of B) (S := CommRingCat.of C) a
  have h1 : IsPullback φ.op (CommRingCat.ofHom (algebraMap S C)).op
      (CommRingCat.ofHom (algebraMap R B)).op (CommRingCat.ofHom (algebraMap R S)).op :=
    IsPullback.of_map_of_faithful Scheme.Spec h
  have h2 : IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom (algebraMap S C)) φ := h1.unop
  letI : Algebra B C := φ.hom.toAlgebra
  letI : Algebra R C := ((algebraMap S C).comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h2.w)
  haveI : Algebra.IsPushout R S B C := CommRingCat.isPushout_iff_isPushout.mp h2
  exact ⟨Algebra.IsPushout.equiv R S B C⟩
end GlobalTheory
