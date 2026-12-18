-- Prove2me | solution 1 for GlobalTheory.TanSec.Glue.isCombAtG_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:12:33.238572+00:00
-- url     : https://prove2.me/submissions/ac535bcc-9aa6-46ce-8f82-3a2ba1408eaf

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Theorems.hex_d5.hex_58.Thm_GlobalTheory_TanSec_Glue_isCombAtG_of_tanEv
import Theorems.hex_a5.hex_77.Thm_GlobalTheory_TanSec_Glue_val_eq_sum_coef
import Theorems.hex_de.hex_e3.Thm_GlobalTheory_TanSec_Glue_appLE_dualApp_sec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e3.hex_de.Thm_GlobalTheory_DualPull_dualApp_theta
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_LieVB_exists_isFrame_omega
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_PrimeSection_appLE_appLE
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_67.hex_fc.Thm_GlobalTheory_SameZeroScheme_appLE_appLE
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_40.hex_26.Thm_GlobalTheory_ZM_RepBC_appLE_appLE
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.TanSec GlobalTheory.TanSec.Glue
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO)
namespace GlobalTheory.TanSec.Glue
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : GlobalTheory.LocM.Mdl Y i₀) (X : Scheme.{0}) (h : X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x → ∀ (hfr : ∀ a, GlobalTheory.VB.IsFrame (GlobalTheory.TanSec.secX Z h x a)) (k : Type) [Field k] (w : Sp k ⟶ X) (a a' : Fin Z.m) (φ : Γ(Z.X, (Z.U a).1) →+* k) (φ' : Γ(Z.X, (Z.U a').1) →+* k), spMap φ ≫ Z.chart a = w ≫ h → spMap φ' ≫ Z.chart a' = w ≫ h → ∀ j, IsCombAtG (Y Z.i).t (w ≫ h ≫ Z.π) (fun i => (Z.fr a).bc φ (x i).1 (x i).2) (fun i => valF w _ (GlobalTheory.ChainPts.coef false (hfr a) (hfr a') i j)) ((Z.fr a').bc φ' (x j).1 (x j).2) := by
  intro E _ _ _ H Dw Xo p W Y i₀ Z X h r x _ hfr k _ w a a' φ φ' hφ hφ' j
  have := (Y Z.i).t.semi
  have := (Y Z.i).t.semi.smooth
  have hpt {S : Scheme.{0}} (g : Sp k ⟶ S) {U : S.Opens} (hU : g default ∈ U) : ⊤ ≤ g ⁻¹ᵁ U := fun q _ => by
    rw [Subsingleton.elim q default]; exact hU
  have hch (b : Fin Z.m) (ψ : Γ(Z.X, (Z.U b).1) →+* k) (hψ : spMap ψ ≫ Z.chart b = w ≫ h) :
      (w ≫ h) default ∈ (Z.U b).1 := by
    rw [← hψ]
    exact (chart_image_top Z b).le ⟨spMap ψ default, trivial, rfl⟩
  have htan (b : Fin Z.m) (ψ : Γ(Z.X, (Z.U b).1) →+* k) (hψ : spMap ψ ≫ Z.chart b = w ≫ h) (i : Fin r) :
      IsTanAtG (Y Z.i).t (w ≫ h ≫ Z.π) ((Z.fr b).bc ψ (x i).1 (x i).2) :=
    LieMet.isTan_map ψ (by rw [← Category.assoc, hψ, Category.assoc]) ((Z.frame b).1 _ _).1
  obtain ⟨V, n, m, hx, hm⟩ := exists_isFrame_omega (Y Z.i).t.G ((w ≫ h ≫ Z.π) default)
  have hV := hpt _ hx
  refine isCombAtG_of_tanEv _ hV hm (htan a φ hφ) (htan a' φ' hφ' j) _ fun b => ?_
  let T : Z.X.Opens := ((Z.U a).1 ⊓ (Z.U a').1) ⊓ Z.π ⁻¹ᵁ V
  have hgT : ⊤ ≤ (w ≫ h) ⁻¹ᵁ T := hpt _ ⟨⟨hch a φ hφ, hch a' φ' hφ'⟩, hx⟩
  have hwT : ⊤ ≤ w ⁻¹ᵁ h ⁻¹ᵁ T := hgT
  have hT' : h ⁻¹ᵁ T ≤ h ⁻¹ᵁ (Z.U a).1 ⊓ h ⁻¹ᵁ (Z.U a').1 :=
    le_inf (h.preimage_mono (inf_le_left.trans inf_le_left)) (h.preimage_mono (inf_le_left.trans inf_le_right))
  let μ : Γ(om Z, T) := pullbackSections Z.π _ inf_le_right (m b)
  let L : Γ(lieX Z h, h ⁻¹ᵁ (Z.U a).1 ⊓ h ⁻¹ᵁ (Z.U a').1) → k := fun σ =>
    (Scheme.ΓSpecIso (.of k)).hom (w.appLE _ ⊤ hwT
      (dualApp ((theta h (om Z)).app _ σ) hT' (pullbackSections h (om Z) le_rfl μ)))
  have hL (c : Fin Z.m) (ψ : Γ(Z.X, (Z.U c).1) →+* k) (hψ : spMap ψ ≫ Z.chart c = w ≫ h) (i : Fin r)
      (hc : T ≤ (Z.U c).1) (hc' : h ⁻¹ᵁ (Z.U a).1 ⊓ h ⁻¹ᵁ (Z.U a').1 ≤ h ⁻¹ᵁ (Z.U c).1) :
      L (resM _ hc' (secX Z h x c i)) = tanEv _ (htan c ψ hψ i) hV (m b) := by
    have e : resM _ hc' (secX Z h x c i) = pullbackSections h _ hc' (TanSec.sec Z c (Z.fr c (x i).1 (x i).2)) :=
      res_pullbackSections h _ _ _ _
    rw [e]
    refine Eq.trans (congrArg (Scheme.ΓSpecIso (.of k)).hom ?_) (appLE_dualApp_sec Z c ((Z.frame c).1 _ _).1 ψ hψ (Category.assoc _ _ _)
      (htan c ψ hψ i) hV (m b) hc inf_le_right hgT)
    exact (congrArg (w.appLE _ ⊤ hwT) (dualApp_theta h _ hc hc' hT' le_rfl μ)).trans (appLE_appLE rfl _ _ _ _)
  rw [← hL a' φ' hφ' j (inf_le_left.trans inf_le_right) inf_le_right]
  refine (val_eq_sum_coef (theta h (om Z)) (hfr a) (hfr a') w hT' hwT _ j).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (_ * ·) (hL a φ hφ i (inf_le_left.trans inf_le_left) inf_le_left)
end GlobalTheory.TanSec.Glue
