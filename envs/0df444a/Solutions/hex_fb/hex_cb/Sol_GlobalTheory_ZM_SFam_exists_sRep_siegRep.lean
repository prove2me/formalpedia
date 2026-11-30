-- Prove2me | solution 1 for GlobalTheory.ZM.SFam.exists_sRep_siegRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:55.01783+00:00
-- url     : https://prove2.me/submissions/1fea987d-40a5-40a8-8747-c45d333f939a

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELOfTmap
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_d1.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_DenseGenericOfFlat
import Theorems.hex_56.hex_a7.Thm_GlobalTheory_ZM_dense_generic_of_flat
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d5.hex_f7.Thm_GlobalTheory_ZM_SFam_isReduced_and_dense
import Theorems.hex_74.hex_77.Thm_GlobalTheory_ZM_SFam_siegRep
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_AmpleLocal_pb_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_eb.Thm_GlobalTheory_SiegelPullComp_pb_comp
import Theorems.hex_ac.hex_af.Thm_GlobalTheory_SiegelPullComp_pb_id
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_d6.hex_ec.Thm_GlobalTheory_WeierstrassCurve_points
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ZM_SFam_sRep
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZM
open GlobalTheory.SiegelRingChange GlobalTheory.SiegelPullComp
variable {o : Type} [CommRing o] {S : Scheme.{0}} {g h k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o}
namespace GlobalTheory.ZM
namespace SFam
theorem _root_.solution {p M : ℕ} (hM : M ≠ 0) (F : SFam h M (zetaZP p M)) (Ag : SiegelFamily h p M)
    (H : SRep Ag) : ∃ Ag' : SiegelFamily h p M, SRep Ag' ∧ GlobalTheory.Models.SiegRep Ag' := by
  obtain ⟨hsep, hrep⟩ := H
  obtain ⟨hr, hd⟩ := F.isReduced_and_dense
  have := Ag.smooth
  have : Smooth Ag.s := SmoothOfRelativeDimension.smooth (n := h * (h + 1) / 2) (f := Ag.s)
  have : IsReduced Ag.X := isReduced_of_smooth_of_isReduced Ag.s
  obtain ⟨f, hf, hpf⟩ := hrep F.X F.s F.univ hr hd F.princ
  obtain ⟨g, hg, hpg⟩ := F.rep Ag.X Ag.s Ag.univ inferInstance (dense_generic_of_flat Ag.s) Ag.princ
  have hfg : f ≫ g = 𝟙 _ :=
    F.hom_ext F.univ _ _ (by rw [Category.assoc, hg, hf, Category.id_comp]) (pb_comp hpg hpf) (pb_id _)
  have : IsSeparated (g ≫ F.s) := by rw [hg]; exact hsep
  have : IsSeparated g := IsSeparated.of_comp g F.s
  have : IsClosedImmersion (f ≫ g) := by rw [hfg]; infer_instance
  have : IsClosedImmersion f := IsClosedImmersion.of_comp f g
  have := Ag.qc
  have qc : QuasiCompact F.s := by rw [← hf]; infer_instance
  refine ⟨⟨F.X, F.s, F.smooth, qc, F.univ, F.princ, ?_, ?_⟩, ?_, ?_⟩
  · intro C O _ _ _ _ _ _ _ _ hu hp β o ho ha
    obtain ⟨y, hy, hpy⟩ := Ag.points C O hu hp β o ho ha
    exact ⟨y ≫ g, by rw [Category.assoc, hg, hy], pb_comp hpg hpy⟩
  · intro K _ x o h₁ h₂
    have key : ∀ (s₁ : Sp (DualNumber K) ⟶ Sp (ZP p M)) (o₁ : SiegPre h M (zetaZP p M) s₁),
        s₁ = (x ≫ f) ≫ Ag.s → SiegPB o₁ Ag.univ (x ≫ f) → SiegPB o₁ Ag.univ (constPt (x ≫ f)) →
        x ≫ f = constPt (x ≫ f) := by
      rintro s₁ o₁ rfl
      exact Ag.unram K (x ≫ f) o₁
    have hc : constPt (x ≫ f) = constPt x ≫ f := by simp only [constPt, Category.assoc]
    have e : x ≫ f = constPt x ≫ f := by
      rw [← hc]
      refine key _ o (by rw [Category.assoc, hf]) (pb_comp hpf h₁) ?_
      rw [hc]
      exact pb_comp hpf h₂
    calc x = x ≫ (f ≫ g) := by rw [hfg, Category.comp_id]
      _ = (x ≫ f) ≫ g := (Category.assoc _ _ _).symm
      _ = (constPt x ≫ f) ≫ g := by rw [e]
      _ = constPt x := by rw [Category.assoc, hfg, Category.comp_id]
  · exact F.sRep F.smooth qc F.princ _ _
  · exact F.siegRep F.smooth qc F.princ _ _
end SFam
end GlobalTheory.ZM
