-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.eq_fromOfGlobalSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:36:17.88149+00:00
-- url     : https://prove2.me/submissions/6be7380d-18dc-42b9-9842-8fcff7a1a43d

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Theorems.hex_9d.hex_5f.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_corr_fromOfGlobalSections
import Theorems.hex_ce.hex_0f.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjHom_isUnit___appTop_b013236f49ec
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
variable (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
variable {𝒜}
namespace GroundTheory.Arith.SchemeCoh.ProjHom
private theorem _root_.p2mImportedProof {ι : Type*} (r : ι → A) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hr : ∀ i, r i ∈ 𝒜 (d i)) (hcov : ⨆ i, Proj.basicOpen 𝒜 (r i) = ⊤) (g : X ⟶ Proj 𝒜)
    (hg : ∀ i, g ⁻¹ᵁ Proj.basicOpen 𝒜 (r i) = X.basicOpen (f (r i)))
    (hc : ∀ i k a (ha : a ∈ 𝒜 (k • d i)),
      corr 𝒜 g (r i) _ (hg i).ge (Away.mk 𝒜 (hr i) k a ha) *
        (X.basicOpen (f (r i))).ι.appTop (f (r i)) ^ k =
        (X.basicOpen (f (r i))).ι.appTop (f a)) :
    g = Proj.fromOfGlobalSections 𝒜 f hf := by
  refine hom_ext 𝒜 r d hd hr hcov (fun i => X.basicOpen (f (r i))) hg
    (fun i => Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf (hd i) (hr i)) fun i => ?_
  ext y
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (hr i) y
  exact ((isUnit_ι_appTop (f (r i))).pow k).mul_left_injective
    ((hc i k a ha).trans (corr_fromOfGlobalSections 𝒜 f hf (hd i) (hr i) k a ha).symm)
end GroundTheory.Arith.SchemeCoh.ProjHom

private abbrev p2mImportedClaim.{p2mUniv0,p2mUniv1,p2mUniv2} : Prop := type_of% @p2mImportedProof.{p2mUniv0,p2mUniv1,p2mUniv2}
theorem _root_.solution.{p2mUniv0,p2mUniv1,p2mUniv2} : p2mImportedClaim.{p2mUniv0,p2mUniv1,p2mUniv2} := @p2mImportedProof.{p2mUniv0,p2mUniv1,p2mUniv2}
