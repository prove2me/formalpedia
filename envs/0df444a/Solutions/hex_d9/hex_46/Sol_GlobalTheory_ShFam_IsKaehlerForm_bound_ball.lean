-- Prove2me | solution 1 for GlobalTheory.ShFam.IsKaehlerForm.bound_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:41.215497+00:00
-- url     : https://prove2.me/submissions/fb969c8f-e45a-48f0-86f8-470136f54d29

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_c3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerFormLocallyBounded
import Theorems.hex_0a.hex_2c.Thm_GlobalTheory_ShFam_continuousAt_wd_wdb
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam
namespace GlobalTheory.ShFam
namespace IsKaehlerForm
theorem _root_.solution {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {d : ℕ}
    {R : AnRead p σ d} {a : ChartForm p σ d} (h : IsKaehlerForm R a) (c : AlgChart p σ d) {y : CxPts p σ}
    (hy : y ∈ c.e.source) : ∃ ε > 0, ∃ B : ℝ, ∀ w ∈ Metric.ball (c.e y) ε, w ∈ c.e.target ∧
      ∀ ξ : ReciprocityTheory.L2DbarEstimates.V d, a c (c.e.symm w) ξ.ofLp ≤ B * ‖ξ‖ ^ 2 := by
  obtain ⟨W, φ, hyW, hWo, hs, e⟩ := h.1 y
  set O := c.e.target ∩ c.e.symm ⁻¹' W with hO
  have hOo : IsOpen O := GlobalTheory.ChartGlue.isOpen_over c.e hWo
  have hv : c.e y ∈ O := GlobalTheory.ChartGlue.mem_over c.e hy hyW
  have hc : ContDiffOn ℝ ∞ (φ ∘ c.e.symm) O := hs.chart hWo c
  set g : ReciprocityTheory.L2DbarEstimates.V d → ℂ := fun v => ((φ (c.e.symm v) : ℝ) : ℂ) with hg
  have hgc : ContDiffOn ℝ ∞ g O := Complex.ofRealCLM.contDiff.comp_contDiffOn hc
  have hg2 : ContDiffAt ℝ 2 g (c.e y) := (hgc.contDiffAt (hOo.mem_nhds hv)).of_le ENat.LEInfty.out
  set N : ReciprocityTheory.L2DbarEstimates.V d → ℝ := fun w => ∑ j, ∑ k, ‖ReciprocityTheory.L2DbarEstimates.wd d j (ReciprocityTheory.L2DbarEstimates.wdb d k g) w‖ with hN
  have hNc : ContinuousAt N (c.e y) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      (continuousAt_wd_wdb hg2 j k).norm
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.1 hNc 1 one_pos
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 hOo _ hv
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (N (c.e y) + 1) / Real.pi, fun w hw => ?_⟩
  have hw₁ : dist w (c.e y) < δ₁ := lt_of_lt_of_le hw (min_le_left _ _)
  have hwO : w ∈ O := hb₂ (lt_of_lt_of_le (Metric.mem_ball.1 hw) (min_le_right _ _))
  refine ⟨hwO.1, fun ξ => ?_⟩
  have hN1 : N w ≤ N (c.e y) + 1 := by
    have := hb₁ hw₁
    rw [Real.dist_eq] at this
    linarith [le_abs_self (N w - N (c.e y))]
  have hsrc : c.e.symm w ∈ c.e.source := c.e.map_target hwO.1
  rw [e c _ hsrc hwO.2, ddcForm, AlgChart.levi, c.e.right_inv hwO.1]
  have hL : (ReciprocityTheory.L2DbarEstimates.leviV d (fun v => ((φ (c.e.symm v) : ℝ) : ℂ)) w ξ.ofLp).re ≤ N w * ‖ξ‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ?_
    unfold ReciprocityTheory.L2DbarEstimates.leviV
    refine (norm_sum_le _ _).trans ?_
    rw [hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc, sq]
    have hj := PiLp.norm_apply_le ξ j
    have hk := PiLp.norm_apply_le ξ k
    exact mul_le_mul_of_nonneg_left (mul_le_mul hj hk (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (hL.trans ?_) Real.pi_pos.le
  exact mul_le_mul_of_nonneg_right hN1 (sq_nonneg _)
end IsKaehlerForm
end GlobalTheory.ShFam
