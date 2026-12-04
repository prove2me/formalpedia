-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.exists_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:38:35.232551+00:00
-- url     : https://prove2.me/submissions/52467518-5586-4e34-850e-61c2acc8c771

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_87.hex_05.Thm_GlobalTheory_BasicOpenLocalExtension_mem_basicOpen_of_mem_closure
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {S T X Y : Scheme.{0}} (f : X ⟶ S) [UniversallyClosed f] (q : Y ⟶ S)
    (j : T ⟶ Y) [IsDominant j] (g : T ⟶ X) (hq : g ≫ f = j ≫ q) {ι : Type} (U : ι → X.Opens)
    (hU : IsOpenCover U) (hg : ∀ i (W : T.Opens), W ≤ g ⁻¹ᵁ U i) (y : Y) :
    ∃ i, ∀ (V : Y.Opens) (s : Γ(Y, V)) (a : Γ(X, U i)), y ∈ V →
      j.app V s * g.appLE (U i) (j ⁻¹ᵁ V) (hg _ _) a = 1 → y ∈ Y.basicOpen s := by
  let γ : T ⟶ pullback f q := pullback.lift g j hq
  have e₁ : γ ≫ pullback.fst f q = g := pullback.lift_fst _ _ _
  have e₂ : γ ≫ pullback.snd f q = j := pullback.lift_snd _ _ _
  have hcl : IsClosedMap (pullback.snd f q) := (pullback.snd f q).isClosedMap
  have hy : y ∈ (pullback.snd f q) '' closure (Set.range γ) := by
    refine (hcl _ isClosed_closure).closure_subset_iff.2 ?_ (j.denseRange y)
    rintro _ ⟨t, rfl⟩
    exact ⟨γ t, subset_closure ⟨t, rfl⟩, by rw [← Scheme.Hom.comp_apply, e₂]⟩
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨i, hi⟩ := hU.exists_mem (pullback.fst f q z)
  refine ⟨i, fun V s a hV h ↦ ?_⟩
  let W : (pullback f q).Opens := pullback.fst f q ⁻¹ᵁ U i ⊓ pullback.snd f q ⁻¹ᵁ V
  have hle : γ ⁻¹ᵁ W ≤ j ⁻¹ᵁ V := by
    rw [← e₂]
    exact fun t ht ↦ ht.2
  have H := mem_basicOpen_of_mem_closure γ W z hz ⟨hi, hV⟩
    ((pullback.fst f q).appLE (U i) W inf_le_left a)
    ((pullback.snd f q).appLE V W inf_le_right s) (by
      have h' := congrArg (T.presheaf.map (homOfLE hle).op) h
      rw [map_one, map_mul] at h'
      rw [← h']
      congr 1
      · rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE,
          Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]
        simp only [e₂]
      · rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]
        simp only [e₁])
  rw [Scheme.basicOpen_appLE] at H
  exact H.2
end GlobalTheory.BasicOpenLocalExtension
