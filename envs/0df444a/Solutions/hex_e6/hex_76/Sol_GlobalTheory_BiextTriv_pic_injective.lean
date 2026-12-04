-- Prove2me | solution 1 for GlobalTheory.BiextTriv.pic_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:24.782968+00:00
-- url     : https://prove2.me/submissions/72c78731-1722-4407-916a-2f55c7664cba

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Theorems.hex_a7.hex_66.Thm_GlobalTheory_BiextTriv_const_aug
import Theorems.hex_d3.hex_d0.Thm_GlobalTheory_BiextTriv_expand_aug
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_f5.hex_b1.Thm_GlobalTheory_TorusUnit_isPullback_expand
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.BiextTriv
open GlobalTheory.GeneratorLaw GlobalTheory.TorusUnit
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {Y : Over S}
namespace GlobalTheory.BiextTriv
theorem _root_.solution [Module.Free ℤ X] [IsAffine Y.left] [IsDomain Γ(Y.left, ⊤)] [IsIntegrallyClosed Γ(Y.left, ⊤)] :
    Function.Injective (CommRing.Pic.mapRingHom ((unitSec X Y).appLE ⊤ ⊤ le_top).hom) := by
  let R := Γ(Y.left, ⊤)
  let y : Spec R ⟶ Y.left := Y.left.isoSpec.inv
  have i1 : IsIso (prodPoint (fromInt X R) (Spec.map (const X R) ≫ y)) := (isPullback_expand (X := X) y).isIso_fst_of_isIso
  have i2 : IsIso (expand (X := X) y) := by
    have : IsIso (prodPoint (fromInt X R) (Spec.map (const X R) ≫ y)).appTop :=
      inferInstanceAs (IsIso ((prodPoint (fromInt X R) (Spec.map (const X R) ≫ y)).app ⊤))
    rw [expand, value]; infer_instance
  have cp : ∀ {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (M), CommRing.Pic.mapRingHom g.hom
      (CommRing.Pic.mapRingHom f.hom M) = CommRing.Pic.mapRingHom (f ≫ g).hom M :=
    fun f g M => CommRing.Pic.mapRingHom_mapRingHom
  have a : Function.Injective (CommRing.Pic.mapRingHom (expand (X := X) y).hom) := by
    apply Function.LeftInverse.injective (g := CommRing.Pic.mapRingHom (inv (expand (X := X) y)).hom)
    intro M
    rw [CommRing.Pic.mapRingHom_mapRingHom, ← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id,
      CommRing.Pic.mapRingHom_id_apply]
  have b : Function.Injective (CommRing.Pic.mapRingHom (aug X R).hom) := by
    have s : Function.Surjective (CommRing.Pic.mapRingHom (const X R).hom) := by
      have : CommRing.Pic.mapRingHom (const X R).hom = CommRing.Pic.mapAlgebra R (AddMonoidAlgebra R X) :=
        CommRing.Pic.mapRingHom_algebraMap
      rw [this]
      exact (pic_mapAlgebra_groupAlgebra_bijective R X).2
    intro M M' h
    obtain ⟨M, rfl⟩ := s M
    obtain ⟨M', rfl⟩ := s M'
    rw [cp, cp, const_aug, CommRingCat.hom_id, CommRing.Pic.mapRingHom_id_apply,
      CommRing.Pic.mapRingHom_id_apply] at h
    rw [h]
  have e : (unitSec X Y).appLE ⊤ ⊤ le_top = (unitSec X Y).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
  intro M M' h
  apply a
  apply b
  rw [e] at h
  rw [cp, cp, expand_aug, ← cp, ← cp _ _ M', h]
end GlobalTheory.BiextTriv
