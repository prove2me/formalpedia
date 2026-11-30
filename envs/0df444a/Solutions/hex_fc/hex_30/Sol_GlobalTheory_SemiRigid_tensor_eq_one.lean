-- Prove2me | solution 1 for GlobalTheory.SemiRigid.tensor_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:27:12.003413+00:00
-- url     : https://prove2.me/submissions/f0270021-58de-4c15-825f-adccb8d83764

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_OneTmulNeZeroOfDomain
import Definitions.hex_18.hex_65.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsNoetherianModelOfSmooth
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoAppTopOfIsAffine
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqCompSectionOfSurjectiveAppTop
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_ea.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExtOfForallQuotient
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_ab.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GroupRingHomConstOfLaurent
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Theorems.hex_82.hex_00.Thm_GlobalTheory_SemiRigid_torus_tensor_eq_one
import Theorems.hex_6c.hex_dd.Thm_GlobalTheory_SemiRigid_exists_desc
import Theorems.hex_df.hex_ad.Thm_GlobalTheory_SemiRigid_epi_of_fpqc
import Theorems.hex_e9.hex_a3.Thm_GlobalTheory_SemiRigid_exists_eq_mul
import Theorems.hex_c4.hex_cc.Thm_GlobalTheory_SemiRigid_abelian_tensor_eq_one
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_34.hex_13.Thm_GlobalTheory_isIntegral_pullback_of_smooth
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_torusExtension_smooth_geometricallyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiRigid
open SplitTorus
variable {K : Type} [Field K]
namespace GlobalTheory.SemiRigid
theorem _root_.solution {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H] (D : TorusExtension G)
    (E : TorusExtension H) (W : Over (Spec (.of K))) [IsIntegral W.left] (w : 𝟙_ _ ⟶ W)
    (f : G ⊗ W ⟶ H) (h₁ : lift 1 (𝟙 W) ≫ f = 1) (h₂ : lift (𝟙 G) (toUnit _ ≫ w) ≫ f = 1) :
    f = 1 := by
  letI := D.addCommGroup
  letI := D.grpB
  have := D.free
  have := D.finite
  have := D.i_hom
  have := D.q_hom
  have := D.q_flat
  have := D.q_surjective
  have := D.q_quasiCompact
  obtain ⟨-, -, _, _, -⟩ := torusExtension_smooth_geometricallyConnected G D
  have := (torusExtension_smooth_geometricallyConnected H E).2.2.2.2
  have : IsIntegral (G ⊗ W).left := isIntegral_pullback_of_smooth G.hom W.hom
  let T := splitTorus (Spec (.of K)) D.X
  let act : T ⊗ (G ⊗ W) ⟶ G ⊗ W :=
    lift ((fst T _ ≫ D.i) * (snd T _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  have hax : ∀ {Z : Over (Spec (.of K))} (x : Z ⟶ G), lift x (toUnit _ ≫ w) ≫ f = 1 := fun x ↦ by
    rw [← MonObj.comp_one x, ← h₂, comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]
  have hact : ∀ {Z : Over (Spec (.of K))} (τ : Z ⟶ T) (b : Z ⟶ G ⊗ W),
      lift τ b ≫ act = lift ((τ ≫ D.i) * (b ≫ fst _ _)) (b ≫ snd _ _) := fun τ b ↦ by
    simp only [act, comp_lift, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]
  have hinv : act ≫ f = snd _ _ ≫ f := by
    rw [← mul_inv_eq_one]
    refine torus_tensor_eq_one E D.X (G ⊗ W) (lift η w) _ ?_ ?_
    · rw [MonObj.comp_mul, GrpObj.comp_inv, reassoc_of% hact, lift_snd_assoc, MonObj.one_comp,
        _root_.one_mul, ← comp_lift, lift_fst_snd, Category.comp_id, mul_inv_cancel]
    · rw [MonObj.comp_mul, GrpObj.comp_inv, reassoc_of% hact, lift_snd_assoc, comp_lift, lift_snd,
        hax, hax, inv_one, _root_.mul_one]
  obtain ⟨g, rfl⟩ := exists_desc (D.q ▷ W) f fun Z a b h ↦ by
    have e₁ := h =≫ fst _ _
    have e₂ := h =≫ snd _ _
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at e₁ e₂
    obtain ⟨τ, hτ⟩ := exists_eq_mul D.isKernel (a := a ≫ fst _ _) (b := b ≫ fst _ _)
      (by simpa using e₁)
    have : a = lift τ b ≫ act := by rw [hact, ← hτ, ← e₂, ← comp_lift, lift_fst_snd, Category.comp_id]
    rw [this, Category.assoc, hinv, lift_snd_assoc]
  have := epi_of_fpqc D.q
  have : g = 1 := by
    refine abelian_tensor_eq_one D.isAbelian W w g ?_ ?_
    · rw [← h₁, lift_whiskerRight_assoc, MonObj.one_comp]
    · rw [← cancel_epi D.q, MonObj.comp_one, ← h₂, lift_whiskerRight_assoc, comp_lift_assoc,
        Category.comp_id, Category.id_comp, comp_toUnit_assoc]
  rw [this, MonObj.comp_one]
end GlobalTheory.SemiRigid
