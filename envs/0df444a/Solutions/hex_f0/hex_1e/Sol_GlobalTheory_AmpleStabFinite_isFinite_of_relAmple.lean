-- Prove2me | solution 1 for GlobalTheory.AmpleStabFinite.isFinite_of_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:14:20.625036+00:00
-- url     : https://prove2.me/submissions/5c438ccf-ab93-4634-ae98-d81281071eb2

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Theorems.hex_46.hex_3c.Thm_GlobalTheory_AmpleStabFinite_cls_pw
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_AmpleStabFinite_pull_spec_local
import Theorems.hex_d1.hex_be.Thm_GlobalTheory_AmpleStabFinite_isAffine_of_quasiAffine
import Theorems.hex_aa.hex_5f.Thm_GlobalTheory_AmpleStabFinite_quasiAffine_of_pull_add
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_AmpleStabFinite_add_inv_eq
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpleStabFinite
open GlobalTheory.CechPic
namespace GlobalTheory.AmpleStabFinite
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] (B : Over (Spec (CommRingCat.of R))) [GrpObj B] [IsCommMonObj B], IsAbelianScheme B → ∀ L O : LB B.left, L.IsLB → O.IsLB → RelAmple B L → ∀ (H : Over (Spec (CommRingCat.of R))) (j : H ⟶ B), IsClosedImmersion j.left → (∀ (T : Over (Spec (CommRingCat.of R))) (x : T ⟶ B), (∀ p : (T).left, ∃ U : (T).left.Opens, p ∈ U ∧ Triv ((LB.div (translDiff B L x) (O.pull (snd (T) B).left)).pull ((fst (T) B).left ⁻¹ᵁ U).ι)) ↔ ∃ y : T ⟶ H, y ≫ j = x) → IsFinite H.hom := by
  intro hG R _ B _ _ hB L O hL hO hA H j hj hH
  obtain ⟨d, -, n, s, hc, ha⟩ := (GlobalTheory.Unif.relAmple_iff_veryAmpleBy R B L hL).1 hA
  have := hB.proper
  have : IsProper H.hom := by rw [← Over.w j]; infer_instance
  suffices LocallyQuasiFinite H.hom from .of_isProper_of_locallyQuasiFinite _
  refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun z => ?_
  rcases Set.eq_empty_or_nonempty (H.hom ⁻¹' {z}) with h0 | ⟨h, hh⟩
  · rw [h0]; exact Set.finite_empty
  let K : Type := H.left.residueField h
  let y₀ : Spec (CommRingCat.of K) ⟶ H.left := H.left.fromSpecResidueField h
  let P : Over (Spec (CommRingCat.of R)) := Over.mk (y₀ ≫ H.hom)
  let y : P ⟶ H := Over.homMk y₀ rfl
  let π : (H ⊗ P).left ⟶ H.left := (fst H P).left
  let q : (H ⊗ P).left ⟶ Spec (CommRingCat.of K) := (snd H P).left
  have hpb : IsPullback π q H.hom (y₀ ≫ H.hom) := IsPullback.of_hasPullback H.hom P.hom
  have : IsProper q := MorphismProperty.of_isPullback hpb inferInstance
  have : IsAffineHom π := MorphismProperty.of_isPullback hpb.flip inferInstance
  have key := add_inv_eq hG hB hL hO (fst H P ≫ j) (snd H P ≫ y ≫ j) ((hH _ _).2 ⟨_, rfl⟩)
    ((hH _ _).2 ⟨snd H P ≫ y, Category.assoc _ _ _⟩)
  rw [← GrpObj.comp_inv (snd H P), Over.comp_left _ _ _ (snd H P), Over.comp_left _ _ _ (snd H P), pull_comp (snd H P).left,
    pull_comp (snd H P).left, pull_spec_local (K := K) (y ≫ j).left, pull_spec_local (K := K) (y ≫ j)⁻¹.left,
    map_zero, add_zero] at key
  have : CompactSpace (H ⊗ P).left := QuasiCompact.compactSpace_of_compactSpace q
  have : IsAffineHom (fst H P ≫ j).left := inferInstanceAs (IsAffineHom (π ≫ j.left))
  have : (H ⊗ P).left.IsQuasiAffine := quasiAffine_of_pull_add (fst H P ≫ j).left ((fst H P ≫ j)⁻¹).left
    (isLB_pw hL d) s hc (fun i => (ha i).1) (by
      rw [cls_pw hL, map_zsmul, map_zsmul, ← zsmul_add, key, zsmul_zero])
  have : IsAffine (H ⊗ P).left := isAffine_of_quasiAffine q
  have : IsFinite q := IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  have hfin : (Set.univ : Set (H ⊗ P).left).Finite := by
    have := q.finite_preimage_singleton (IsLocalRing.closedPoint K)
    refine this.subset fun t _ => Subsingleton.elim _ _
  refine (hfin.image π).subset fun w hw => ?_
  have e : H.hom w = (y₀ ≫ H.hom) (IsLocalRing.closedPoint K) := by
    have e₀ : y₀ (IsLocalRing.closedPoint K) = h := Scheme.fromSpecResidueField_apply h _
    exact (show H.hom w = z from hw).trans ((show H.hom h = z from hh).symm.trans (congrArg H.hom e₀).symm)
  obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := H.hom) (g := y₀ ≫ H.hom) w _ e
  exact ⟨t, trivial, ht⟩
end GlobalTheory.AmpleStabFinite
