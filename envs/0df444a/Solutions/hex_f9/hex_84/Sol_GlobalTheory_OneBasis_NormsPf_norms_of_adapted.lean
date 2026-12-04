-- Prove2me | solution 1 for GlobalTheory.OneBasis.NormsPf.norms_of_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:40.26055+00:00
-- url     : https://prove2.me/submissions/8d9a5d4d-44e7-4fc9-a191-68add8f85f22

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChange
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormsOfAdapted
import Theorems.hex_40.hex_41.Thm_GlobalTheory_OneBasis_NormsPf_sum_smul_subtype
import Theorems.hex_45.hex_d5.Thm_GlobalTheory_OneBasis_NormsPf_zero_of_famOf
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_OneBasis_NormsPf_component_basis
import Theorems.hex_bb.hex_9a.Thm_GlobalTheory_OneBasis_NormsPf_vge_comb_iff
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FamFree_eq_of_eq_add_nsmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2e.hex_8e.Thm_GlobalTheory_twistBaseChange_of_finrank_sections_one
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_73.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_fe_move
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_20.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n1a
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_q_shift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.NormsPf
open GlobalTheory.ZH
namespace GlobalTheory.OneBasis.NormsPf
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllDV fun {V} _ _ _ {ϖ} hϖ D Q {F} _ _ {v} hv => ∀ k : ℕ, 1 ≤ k → ∀ (r : ℕ) (cls : Fin r → D.toPre.X) (mu : ℕ) (f : Fin r → ∀ α, D.toPre.SecB k α) (s : Fin r → Fam D.toPre F k), AdFam D Q k cls mu f → (∀ i, GlobalTheory.ZH.FamOf D.toPre F (f i) (s i)) → Norms D Q v k cls s := by
  intro hLL _ _ _ _ V _ _ _ _ _ ϖ hϖ D Q hQ F _ _ _ v hv k hk r cls mu f s hA hs
  classical
  obtain ⟨⟨hshort, hcls, hcov, -⟩, -, hzero, hbas⟩ := hA
  have hG := hLL.1.globalFns
  have hT : TwistBaseChangeStatement := GlobalTheory.twistBaseChange_of_finrank_sections_one fun K _ _ P =>
    (hLL.1.globalSectionsRank K P 1 le_rfl).trans (one_pow _)
  have hsub : ∀ (a : Fin r → F) i₀, (∑ i, a i • s i).s (cls i₀) =
      (∑ i : {i // cls i = cls i₀}, a i • s i).s (cls i₀) := fun a i₀ =>
    sum_smul_subtype (fun i => cls i = cls i₀) a s _ fun i hi =>
      zero_of_famOf (hs i) (hzero i _ fun z hz => hi (hcls i₀ i ⟨z, hz⟩).symm)
  have hB := fun i₀ => component_basis (F := F) hT hk (hbas i₀) (fun i => s i) (fun i => hs i _)
  have hV : ∀ (a : Fin r → F) (q : ℚ) i₀, VGe D F v k (cls i₀) ((∑ i, a i • s i).s (cls i₀)) q ↔
      ∀ i : {i // cls i = cls i₀}, (q : WithTop ℚ) ≤ v (a i) := fun a q i₀ => by
    rw [hsub]
    exact vge_comb_iff hT hϖ hv hk (hbas i₀) (fun i => s i) (fun i => hs i _) (fun i => a i) q
  refine ⟨fun s' => ?_, fun a q => ⟨?_, ⟨fun h i => (hV a q i).1 (h _) ⟨i, rfl⟩, fun h α => ?_⟩,
    fun i h => (hV a q i).1 h ⟨i, rfl⟩⟩⟩
  · have ex : ∀ α, ∃ c : {i // cls i = α} → F, (∃ i₀, cls i₀ = α) →
        s'.s α = (∑ i : {i // cls i = α}, c i • s i).s α := fun α => by
      by_cases h : ∃ i₀, cls i₀ = α
      · obtain ⟨i₀, rfl⟩ := h
        obtain ⟨c, hc⟩ := (hB i₀ (s'.s (cls i₀))).exists
        exact ⟨c, fun _ => by convert hc⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose c hc using ex
    refine existsUnique_of_exists_of_unique ⟨fun i => c (cls i) ⟨i, rfl⟩, fam_ext fun α j => ?_⟩ fun a a' ha ha' => ?_
    · obtain ⟨i₀, z, rfl⟩ := hcov α
      refine congrArg (fun x => x.f j) (GlobalTheory.FamFree.eq_of_eq_add_nsmul hG _ _ ⟨z, rfl⟩ ?_)
      rw [hsub, hc _ ⟨i₀, rfl⟩]
      have e : ∀ α (i : {i // cls i = α}), c α i = c (cls i) ⟨i, rfl⟩ := by rintro _ ⟨i, rfl⟩; rfl
      simp only [← e]
    · funext i
      have h := (hB i (s'.s (cls i))).unique (y₁ := fun i' => a i') (y₂ := fun i' => a' i')
        (by rw [ha, hsub]) (by rw [ha', hsub])
      exact congrFun h ⟨i, rfl⟩
  · rw [n1a V ϖ hϖ D Q hQ F v hv k hk (Finset.univ.image cls) (fun χ => by
      obtain ⟨i, hi⟩ := hcov χ
      exact ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) _ q]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, hV]
    exact ⟨fun h i => h i ⟨i, rfl⟩, fun h i₀ i => by have := h i; rwa [i.2] at this⟩
  · obtain ⟨i₀, z, rfl⟩ := hcov α
    refine (SectionScalarValuation.fe_move hϖ hQ hv k z (cls i₀) _ ((hV a q i₀).2 fun i => h i)).mono ?_
    have h1 := hshort i₀ z
    rw [q_shift hϖ hQ] at h1
    have h2 : (0 : ℤ) ≤ k * Q z + QForm.bOf D.toPre Q z (cls i₀) :=
      nonneg_of_mul_nonneg_right (a := (k : ℤ)) (by linarith) (by omega)
    have h3 : (0 : ℚ) ≤ ((k * Q z + QForm.bOf D.toPre Q z (cls i₀) : ℤ) : ℚ) := by exact_mod_cast h2
    linarith
end GlobalTheory.OneBasis.NormsPf
