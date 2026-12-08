-- Prove2me | solution 2 for GlobalTheory.HkFam.existsUnique_heckeQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:25.701485+00:00
-- url     : https://prove2.me/submissions/6e956d3d-a1b7-4dba-a2d8-e0003d998e9d

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyHeckeCorrespondenceSchemeStatement
import Definitions.hex_85.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObjectStatement
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeomPtRangeEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_21.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHeckeQuotientReducedBase
import Theorems.hex_f5.hex_09.Thm_GlobalTheory_HkFam_kerSet_of_isPullback
import Theorems.hex_cd.hex_71.Thm_GlobalTheory_HkFam_etSet_of_kerSet
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_d0.hex_60.Thm_GlobalTheory_T_exists_isogeny_pullback_heckeModuliObject
import Theorems.hex_a7.hex_d2.Thm_GlobalTheory_T_heckeQuotient_classifyingMap_isogeny_unique
import Theorems.hex_b2.hex_48.Thm_GlobalTheory_T_nonempty_heckeCorrespondenceScheme
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkFam
namespace GlobalTheory.HkFam
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (𝔓 : Ideal (𝓞 E)) (p i : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp (KA l)) (o : Ob D l s) (C : Over S) (j : C ⟶ o.t.G), 1 ≤ D.p + D.q → admitted l 𝔓 p → IsReduced S → IsFinite C.hom → Etale C.hom → IsClosedImmersion j.left → HeckeSet D o.t 𝔓 p i (Set.range j.left) → ∃! f : S ⟶ Xo.X, f ≫ Xo.s = s ∧ ∃ (o' : Ob D l s) (_ : ObjMap o' Xo.univ f) (ψ : o.t.G ⟶ o'.t.G), IsIsog o o' p ψ ∧ IsPullback j (toUnit C) ψ η[o'.t.G] := by
  intro E _ _ _ H D l Xo 𝔓 p i S s o C j hD hA hS hf he hj hK
  obtain ⟨Z⟩ := GlobalTheory.T.nonempty_heckeCorrespondenceScheme E H D l Xo 𝔓 p i hD hA
  obtain ⟨h, ⟨hs, n, hn⟩, -⟩ := Z.rep S s hS o (Set.range j.left) ⟨C, j, hf, he, hj, rfl⟩ hK
  have hid : spMap (RingHom.id (KA l)) = 𝟙 _ := Spec.map_id _
  obtain ⟨o', ⟨n'⟩⟩ := GlobalTheory.obj_pull E H D l (KA l) (KA l) (baseKA l) (baseKA l) (RingHom.id _) _ _
    (Z.π₁ ≫ Xo.s) s h rfl rfl (by rw [hid, Category.comp_id, hs]) Z.o₂
  obtain ⟨⟨ψ, hψ, -⟩, hall⟩ := GlobalTheory.T.exists_isogeny_pullback_heckeModuliObject E H D l p _ _ _ _ h Z.o₁ Z.o₂ o o' n n' Z.ψ
  obtain ⟨hi, hk⟩ := hall ψ hψ
  have hi := hi Z.isog
  have hk := hk Z.K Z.isog.1.1 Z.ker
  rw [← hn] at hk
  obtain ⟨m, -⟩ := ((GlobalTheory.ObjMaps.id_comp_cancel E H D l _ _ _ _ _ _ _ _ _ _ _ _ Xo.univ Z.o₂ o').2 Z.π₂ h Z.m₂).1 n'
  have hfs : (h ≫ Z.π₂) ≫ Xo.s = s := by rw [Category.assoc, Z.base₂, hs]
  have := o'.proper
  refine ⟨h ≫ Z.π₂, ⟨hfs, o', m, ψ, hi, ?_⟩, ?_⟩
  · exact (etSet_of_kerSet S _ _ ψ _ inferInstance hi.1.2.1 hi.1.2.2.1 hk).2 hS C j he hj rfl
  · rintro f ⟨hf₁, o₁, m₁, ψ₁, hi₁, hP⟩
    exact (GlobalTheory.T.heckeQuotient_classifyingMap_isogeny_unique E H D l Xo 𝔓 p i S s o o₁ o' ψ₁ ψ _ f _ m₁ m hA hK hf₁ hfs hi₁ hi
      (kerSet_of_isPullback hP) hk).1
end GlobalTheory.HkFam
