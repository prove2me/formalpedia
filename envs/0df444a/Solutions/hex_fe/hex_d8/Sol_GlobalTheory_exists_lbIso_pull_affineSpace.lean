-- Prove2me | solution 1 for GlobalTheory.exists_lbIso_pull_affineSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:55:37.714854+00:00
-- url     : https://prove2.me/submissions/53f8ffa3-3ad4-4a9b-a47c-5d9c33a4f637

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Theorems.hex_7b.hex_4f.Thm_GlobalTheory_PicAffineSpace_exists_lbIso_pull_of_local
import Theorems.hex_51.hex_2c.Thm_GlobalTheory_PicAffineSpace_exists_local_generator
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_PicAffineSpace_exists_ringEquiv_mvPolynomial
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9f.hex_22.Thm_GlobalTheory_isIntegrallyClosed_sections_of_stalks
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open PicAffineSpace
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] (X : Over (Spec (CommRingCat.of K))) [IsIntegral X.left] [IsLocallyNoetherian X.left], (∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x)) → ∀ (g : ℕ) (N : LB (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin g) K)))) ⊗ X).left), N.IsLB → ∃ N₀ : LB X.left, N₀.IsLB ∧ LBIso N (N₀.pull (snd _ X).left) := by
  intro K _ X _ _ hX g N hN
  let A : Over (Spec (CommRingCat.of K)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin g) K))))
  have H : IsPullback (snd A X).left (fst A X).left X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin g) K)))) :=
    (IsPullback.of_hasPullback A.hom X.hom).flip
  let z : MvPolynomial (Fin g) K →ₐ[K] K := MvPolynomial.aeval fun _ => 0
  let e : X.left ⟶ (A ⊗ X).left := H.lift (𝟙 _) (X.hom ≫ Spec.map (CommRingCat.ofHom z.toRingHom)) (by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : z.toRingHom.comp (algebraMap K (MvPolynomial (Fin g) K)) = RingHom.id K :=
      RingHom.ext fun a => z.commutes a
    rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
  refine exists_lbIso_pull_of_local (snd A X).left e (H.lift_fst _ _ _) hN (fun V hV u => ?_) fun x => ?_
  · obtain ⟨E, hE⟩ := exists_ringEquiv_mvPolynomial H hV
    obtain ⟨r, hr, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (u.isUnit.map E.symm)
    refine ⟨hr.unit, Units.ext ?_⟩
    exact ((E.apply_symm_apply _).symm.trans (congrArg E h)).trans (hE r)
  · obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    haveI : Nonempty V := ⟨⟨x, hx⟩⟩
    haveI := isIntegrallyClosed_sections_of_stalks (Y := X.left)
      (fun y => haveI := hX y; inferInstance) hV
    obtain ⟨E, hE⟩ := exists_ringEquiv_mvPolynomial H hV
    exact exists_local_generator _ hN (isAffineOpen_preimage_of_isPullback H hV) E hE hx
end GlobalTheory
