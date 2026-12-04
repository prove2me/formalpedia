-- Prove2me | solution 1 for GlobalTheory.TUniq.emb_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:52.989504+00:00
-- url     : https://prove2.me/submissions/3a6ca6cd-f2a7-4980-90d3-c44515cefe37

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordOfRatio
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_49.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbedding
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_29.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfMemRange
import Definitions.hex_fb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfCompat
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixGeometricTorsion
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibres
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_12.hex_fa.Thm_GlobalTheory_TUniq_isPullback_whisker
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_71.hex_23.Thm_GlobalTheory_TUniq_emb_move
import Theorems.hex_b5.hex_45.Thm_GlobalTheory_ThetaPtMove_psi_ext
import Theorems.hex_56.hex_90.Thm_GlobalTheory_ZM_EmbedLocal_isPullback_whisker
import Theorems.hex_0f.hex_c3.Thm_GlobalTheory_emb_baseChange
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TUniq
open ReciprocityTheory.ChartRestriction.G.Out
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.TUniq
theorem _root_.solution (h₂ : Laws2) {t : TObj g (N' ^ 2) J b s} {m : ℕ} (hm : m ∣ N') {T : Over S} (hT : IsAffine T.left)
    {σ} (H : t.Emb m T σ) {K : Type} [Field K] {su : Sp K ⟶ Sp o} {u : TObj g (N' ^ 2) J b su} {x : Sp K ⟶ S}
    {ψ : u.A.left ⟶ t.A.left} (h : MapBy u t x ψ) (x₀ : Sp K ⟶ T.left) (hx : x₀ ≫ T.hom = x) :
    ∃ σ₁, u.Emb m (baseOver _) σ₁ ∧ ∀ (B : Type) [Field B] (y₁ : Sp B ⟶ (baseOver _ ⊗ u.A).left)
      (y : Sp B ⟶ (T ⊗ t.A).left), y ≫ (fst T t.A).left = y₁ ≫ (fst _ u.A).left ≫ x₀ →
        y ≫ (snd T t.A).left = y₁ ≫ (snd _ u.A).left ≫ ψ → ∀ w, SecCoord _ σ₁ y₁ w ↔ SecCoord _ σ y w := by
  let k : Over.mk x ⟶ T := Over.homMk x₀ hx
  obtain ⟨σ₀, H₀, c₀⟩ := GlobalTheory.emb_baseChange h₂ o g N' J b S s t m T _ k σ hT (inferInstanceAs (IsAffine (Spec _))) H
  have : IsIso (show (baseOver (Sp K)).left ⟶ (Over.mk x).left from 𝟙 (Sp K)) := inferInstanceAs (IsIso (𝟙 (Sp K)))
  obtain ⟨σ₁, H₁, c₁⟩ := emb_move h hm (T := baseOver _) (T₀ := Over.mk x)
    (show (baseOver (Sp K)).left ⟶ (Over.mk x).left from 𝟙 (Sp K)) rfl H₀
  refine ⟨σ₁, H₁, fun B _ y₁ y e₁ e₂ w => ?_⟩
  obtain ⟨y₀, a₁, a₂⟩ := exists_lift (A := t.A) (T := Over.mk x) (y₁ ≫ (fst (baseOver _) u.A).left)
    (y₁ ≫ (snd (baseOver _) u.A).left ≫ ψ) (by
      rw [Category.assoc, Category.assoc, Category.assoc, h.1.1.w, ← Category.assoc (snd (baseOver _) u.A).left,
        Over.w, ← Over.w (fst (baseOver _) u.A)]
      exact congrArg (fun q => y₁ ≫ q ≫ x) (Category.comp_id _).symm)
  rw [c₁ B y₁ y₀ (a₁.trans (congrArg _ (Category.comp_id _).symm)) a₂, c₀]
  have e : y₀ ≫ (k ▷ t.A).left = y := ThetaPtMove.psi_ext
    (by rw [Category.assoc, (isPullback_whisker t.A k).w, ← Category.assoc, a₁, e₁, Category.assoc]; rfl)
    (by rw [Category.assoc, VVRank.whisker_snd_left, a₂, e₂])
  rw [e]
end GlobalTheory.TUniq
