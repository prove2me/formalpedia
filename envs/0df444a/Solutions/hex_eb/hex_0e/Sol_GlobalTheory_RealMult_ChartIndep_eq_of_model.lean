-- Prove2me | solution 1 for GlobalTheory.RealMult.ChartIndep.eq_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:48.97392+00:00
-- url     : https://prove2.me/submissions/7fde41ff-adac-4b88-bf64-fae8d4c9359c

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructurePullbackExists
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverWithLevel
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_68.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstantStatement
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCubeStatement
import Definitions.hex_fa.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrderStatement
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSeparatedStatement
import Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSerreAmpleStatement
import Definitions.hex_1e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigidStatement
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructurePowerSplitStatement
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureCrtCombineStatement
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGeneratorPullbackRuleStatement
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorEvalOneTmulMul
import Theorems.hex_53.hex_d8.Thm_GlobalTheory_RealMult_ChartIndep_exists_factor
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_RealMult_ChartIndep_exists_refine
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_RealMult_ChartIndep_eq_of_same_chart
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_RealMult_ChartIndep_mem_preimage
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c8.hex_23.Thm_GlobalTheory_ArcUnique_IsFibre_cancel
import Theorems.hex_d5.hex_47.Thm_GlobalTheory_CompIdem_exists_factor
import Theorems.hex_c3.hex_aa.Thm_GlobalTheory_DetExtend_exists_factor
import Theorems.hex_91.hex_07.Thm_GlobalTheory_DetSpread_exists_factor
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_89.hex_fc.Thm_GlobalTheory_ExtensionRigidity_exists_factor
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_FamRep_IsTM_cancel
import Theorems.hex_7e.hex_5d.Thm_GlobalTheory_FieldModel_exists_factor
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_FormalChart_exists_factor
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_31.hex_c8.Thm_GlobalTheory_GtDescent_exists_factor
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_85.hex_37.Thm_GlobalTheory_JacGen_exists_factor
import Theorems.hex_be.hex_df.Thm_GlobalTheory_KeyLine_IsLinePt_cancel
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_KeyRoot_exists_factor
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b1.hex_8e.Thm_GlobalTheory_ModelDescent_exists_factor
import Theorems.hex_11.hex_38.Thm_GlobalTheory_MorAlg_IsPull_cancel
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormGen_exists_factor
import Theorems.hex_13.hex_d6.Thm_GlobalTheory_ParameterRoot_cancel
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_63.hex_fb.Thm_GlobalTheory_PolSpread_exists_factor
import Theorems.hex_67.hex_88.Thm_GlobalTheory_PowTorusProj_exists_factor
import Theorems.hex_c2.hex_d3.Thm_GlobalTheory_PowTorus_exists_factor
import Theorems.hex_0d.hex_18.Thm_GlobalTheory_PowerPullback_exists_factor
import Theorems.hex_e2.hex_eb.Thm_GlobalTheory_RealMult_Obj_IsPullBy_cancel
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_RealMult_Obj_IsPullBy_trans
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_RealMult_Obj_exists_isPullBy
import Theorems.hex_7a.hex_31.Thm_GlobalTheory_Reg_PChart_exists_refine
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_e2.hex_d7.Thm_GlobalTheory_SiegelPointUnique_TriplePB_cancel
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_56.hex_6d.Thm_GlobalTheory_ThetaAffineGlue_IsMap_cancel
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_ThetaCocycle_PullsBack_cancel
import Theorems.hex_44.hex_8e.Thm_GlobalTheory_ThetaSpecialise_PSec_cancel
import Theorems.hex_8a.hex_54.Thm_GlobalTheory_TorusQuotientLift_exists_factor
import Theorems.hex_b2.hex_f0.Thm_GlobalTheory_UU_FormalTorusPts_exists_factor
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_UU_IsCPMap_cancel
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_97.hex_ff.Thm_GlobalTheory_ZH_CrdIso_cancel
import Theorems.hex_a9.hex_08.Thm_GlobalTheory_ZH_ToImm_exists_factor
import Theorems.hex_c9.hex_65.Thm_GlobalTheory_ZM_GenericTrdeg_exists_factor
import Theorems.hex_d8.hex_39.Thm_GlobalTheory_ZM_RepMap_exists_factor
import Theorems.hex_89.hex_d6.Thm_GlobalTheory_ZM_TMap_cancel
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.RuleDescend
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ChartIndep
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}
namespace GlobalTheory.RealMult.ChartIndep
theorem _root_.solution {r₀ : Rule (rapObj 𝔠) R₀ k} {N : ℕ} {M₃ : Scheme.{0}}
    {s : M₃ ⟶ Sp (Localization.Away (N : ℤ))} {U₃ : Obj F 𝔠 M₃} {α : U₃.Level N} {V : M₃.Opens}
    (hM : IsDPModel N s U₃ α V) {M₁ M₂ : Scheme.{0}} {U₁ : Obj F 𝔠 M₁} {U₂ : Obj F 𝔠 M₂}
    {f₁ : M₃ ⟶ M₁} {π₁ : U₃.A.left ⟶ U₁.A.left} (hπ₁ : U₃.IsPullBy U₁ f₁ π₁)
    {f₂ : M₃ ⟶ M₂} {π₂ : U₃.A.left ⟶ U₂.A.left} (hπ₂ : U₃.IsPullBy U₂ f₂ π₂)
    {W₁ : M₁.Opens} (hW₁ : IsAffineOpen W₁) {Y₁ : Obj F 𝔠 (Sp Γ(M₁, W₁))} {φ₁ : Y₁.A.left ⟶ U₁.A.left}
    (hY₁ : Y₁.IsPullBy U₁ hW₁.fromSpec φ₁) {δ₁ : Y₁.DetGen} {h₁ : R₀ ⊗[ℤ] Γ(M₁, W₁)} (hh₁ : IsChartFun r₀ Y₁ δ₁ h₁)
    {W₂ : M₂.Opens} (hW₂ : IsAffineOpen W₂) {Y₂ : Obj F 𝔠 (Sp Γ(M₂, W₂))} {φ₂ : Y₂.A.left ⟶ U₂.A.left}
    (hY₂ : Y₂.IsPullBy U₂ hW₂.fromSpec φ₂) {δ₂ : Y₂.DetGen} {h₂ : R₀ ⊗[ℤ] Γ(M₂, W₂)} (hh₂ : IsChartFun r₀ Y₂ δ₂ h₂)
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra R₀ R] {X : Obj F 𝔠 (Sp R)} {δ : X.DetGen}
    {c : Sp R ⟶ M₃} {τ : X.A.left ⟶ U₃.A.left} (hτ : X.IsPullBy U₃ c τ)
    {ψ₁ : Γ(M₁, W₁) →+* R} {χ₁ : X.A.left ⟶ Y₁.A.left} (hχ₁ : X.IsPullBy Y₁ (spMap ψ₁) χ₁)
    {ψ₂ : Γ(M₂, W₂) →+* R} {χ₂ : X.A.left ⟶ Y₂.A.left} (hχ₂ : X.IsPullBy Y₂ (spMap ψ₂) χ₂)
    (hb₁ : spMap ψ₁ ≫ hW₁.fromSpec = c ≫ f₁) (hτ₁ : χ₁ ≫ φ₁ = τ ≫ π₁)
    (hb₂ : spMap ψ₂ ≫ hW₂.fromSpec = c ≫ f₂) (hτ₂ : χ₂ ≫ φ₂ = τ ≫ π₂)
    {v₁ v₂ : R} (hv₁ : IsPresVal k δ₁ h₁ δ ψ₁ χ₁ v₁) (hv₂ : IsPresVal k δ₂ h₂ δ ψ₂ χ₂ v₂) : v₁ = v₂ := by
  have m₁ := mem_preimage hW₁ hb₁ (IsLocalRing.closedPoint R)
  have m₂ := mem_preimage hW₂ hb₂ (IsLocalRing.closedPoint R)
  obtain ⟨_, ⟨W₃, hW₃, rfl⟩, hm, hle⟩ := M₃.isBasis_affineOpens.exists_subset_of_mem_open
    (show c (IsLocalRing.closedPoint R) ∈ ((f₁ ⁻¹ᵁ W₁ ⊓ f₂ ⁻¹ᵁ W₂ : M₃.Opens) : Set M₃) from ⟨m₁, m₂⟩)
    (f₁ ⁻¹ᵁ W₁ ⊓ f₂ ⁻¹ᵁ W₂).isOpen
  have hle' : W₃ ≤ f₁ ⁻¹ᵁ W₁ ⊓ f₂ ⁻¹ᵁ W₂ := hle
  replace hW₃ : IsAffineOpen W₃ := hW₃
  obtain ⟨ψ₃, rfl⟩ := exists_factor c hW₃ hm
  obtain ⟨Y₃, φ₃, hY₃⟩ := U₃.exists_isPullBy hW₃.fromSpec
  obtain ⟨χ₃, hχ₃, rfl⟩ := hτ.cancel hY₃
  obtain ⟨ε₁, g₁, hg₁, hw₁⟩ := exists_refine hπ₁ hW₁ hY₁ hh₁ hW₃ (hle'.trans inf_le_left) hY₃ hχ₁ hχ₃ hb₁ hτ₁ hv₁
  obtain ⟨ε₂, g₂, hg₂, hw₂⟩ := exists_refine hπ₂ hW₂ hY₂ hh₂ hW₃ (hle'.trans inf_le_right) hY₃ hχ₂ hχ₃ hb₂ hτ₂ hv₂
  exact eq_of_same_chart hM hW₃ hY₃ hg₁ hg₂ hχ₃ hw₁ hw₂
end GlobalTheory.RealMult.ChartIndep
