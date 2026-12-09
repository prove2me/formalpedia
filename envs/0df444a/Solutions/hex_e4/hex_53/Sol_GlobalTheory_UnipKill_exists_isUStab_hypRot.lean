-- Prove2me | solution 1 for GlobalTheory.UnipKill.exists_isUStab_hypRot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:38:28.669858+00:00
-- url     : https://prove2.me/submissions/a557a83c-91fd-4229-9b44-e2a7443b1ce8

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryStabilizerScalingIsotropic
import Theorems.hex_6d.hex_f8.Thm_GlobalTheory_UnipKill_hypRot_smul_mem
import Theorems.hex_74.hex_d5.Thm_GlobalTheory_UnipKill_hypRot_mulVec
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_UnipKill_hypRot_mul_hypRot
import Theorems.hex_be.hex_aa.Thm_GlobalTheory_UnipKill_herm_hypRot
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_90.hex_13.Thm_Formalism_Q3_cc_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_ad.hex_e9.Thm_GlobalTheory_FlagData_cc_herm
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_UnifPoint_div_eq_iff
import Theorems.hex_43.hex_1f.Thm_GlobalTheory_UnipKill_cc_herm
import Theorems.hex_fe.hex_25.Thm_GlobalTheory_UnipKill_cc_inv
import Theorems.hex_aa.hex_85.Thm_GlobalTheory_UnipKill_cc_mul
import Theorems.hex_80.hex_8b.Thm_GlobalTheory_UnipKill_cc_natCast
import Theorems.hex_20.hex_9d.Thm_GlobalTheory_UnipKill_cc_one
import Theorems.hex_1e.hex_e0.Thm_GlobalTheory_UnipKill_cc_sub
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_ce.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_cc_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub



set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.UnipKill
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (ξ η : Fin N → E) (d : ℕ) (ε : E) (c : 𝓞 E), 0 < d → ξ ∈ X.Λ → η ∈ X.Λ → herm X.Gm ξ ξ = 0 → herm X.Gm η η = 0 → herm X.Gm ξ η = d → cc ε = ε → ε ≠ 0 → IsIntegral ℤ ε → IsIntegral ℤ ε⁻¹ → ε - 1 = d * X.den * c → ∃ g : GL (Fin N) E, IsUStab X.Gm X.Λ g ∧ (g : Matrix (Fin N) (Fin N) E).mulVec ξ = ε • ξ := by
  intro E _ _ _ N X ξ η d ε c hd hξ hη hξξ hηη hξη hεr hε0 hεi hεii hεc
  have hdE : (d : E) ≠ 0 := by exact_mod_cast hd.ne'
  have hηξ : herm X.Gm η ξ = d := by rw [← cc_herm X.Gm X.Gm_herm ξ η, hξη, cc_natCast]
  obtain ⟨a, ha_def⟩ : ∃ a : E, a = (ε - 1) / d := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : E, b = (ε⁻¹ - 1) / d := ⟨_, rfl⟩
  have ha : cc a = a := by
    rw [ha_def, div_eq_mul_inv, cc_mul, cc_inv, cc_sub, cc_one, cc_natCast, hεr]
  have hb : cc b = b := by
    rw [hb_def, div_eq_mul_inv, cc_mul, cc_inv, cc_sub, cc_one, cc_natCast, cc_inv, hεr]
  have key : a + b + a * b * d = 0 := by
    rw [ha_def, hb_def]; field_simp; ring
  have key' : b + a + b * a * d = 0 := by linear_combination key
  have ha' : a = (X.den : E) * c := by
    rw [ha_def, div_eq_iff hdE, hεc]; ring
  have hinv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε0
  have hb' : b = -(ε⁻¹ * ((X.den : E) * c)) := by
    rw [hb_def, div_eq_iff hdE]; linear_combination (-ε⁻¹) * hεc + hinv
  have hA : ∀ x ∈ X.Λ, ∀ y ∈ X.Λ, IsIntegral ℤ (a * herm X.Gm x y) := by
    intro x hx y hy
    rw [ha', show (X.den : E) * c * herm X.Gm x y = c * (X.den * herm X.Gm x y) by ring]
    exact (RingOfIntegers.isIntegral_coe c).mul (X.Λ_int x hx y hy)
  have hB : ∀ x ∈ X.Λ, ∀ y ∈ X.Λ, IsIntegral ℤ (b * herm X.Gm x y) := by
    intro x hx y hy
    rw [hb', show -(ε⁻¹ * ((X.den : E) * c)) * herm X.Gm x y =
      -(ε⁻¹ * c * (X.den * herm X.Gm x y)) by ring]
    exact ((hεii.mul (RingOfIntegers.isIntegral_coe c)).mul (X.Λ_int x hx y hy)).neg
  have h01 := hypRot_mul_hypRot X ξ η d a b hξξ hηη hξη hηξ key
  have h10 := hypRot_mul_hypRot X ξ η d b a hξξ hηη hξη hηξ key'
  have hm0 : ∀ x ∈ X.Λ, (1 + a • rk1 X.Gm ξ η + b • rk1 X.Gm η ξ).mulVec x ∈ X.Λ := by
    intro x hx
    rw [hypRot_mulVec]
    exact X.Λ.add_mem (X.Λ.add_mem hx (hypRot_smul_mem X (hA x hx η hη) hξ))
      (hypRot_smul_mem X (hB x hx ξ hξ) hη)
  have hm1 : ∀ x ∈ X.Λ, (1 + b • rk1 X.Gm ξ η + a • rk1 X.Gm η ξ).mulVec x ∈ X.Λ := by
    intro x hx
    rw [hypRot_mulVec]
    exact X.Λ.add_mem (X.Λ.add_mem hx (hypRot_smul_mem X (hB x hx η hη) hξ))
      (hypRot_smul_mem X (hA x hx ξ hξ) hη)
  refine ⟨⟨_, _, h01, h10⟩, ⟨fun x y => ?_, fun x => ⟨hm0 x, fun h => ?_⟩⟩, ?_⟩
  · show herm X.Gm ((1 + a • rk1 X.Gm ξ η + b • rk1 X.Gm η ξ).mulVec x)
      ((1 + a • rk1 X.Gm ξ η + b • rk1 X.Gm η ξ).mulVec y) = herm X.Gm x y
    rw [hypRot_mulVec, hypRot_mulVec]
    exact herm_hypRot X ξ η d a b hξξ hηη hξη hηξ ha hb key x y
  · have := hm1 _ h
    rwa [Matrix.mulVec_mulVec, h10, Matrix.one_mulVec] at this
  · show (1 + a • rk1 X.Gm ξ η + b • rk1 X.Gm η ξ).mulVec ξ = ε • ξ
    rw [hypRot_mulVec, hξη, hξξ, mul_zero, zero_smul, add_zero]
    have : a * d = ε - 1 := by rw [ha_def]; field_simp
    rw [this]; module
end GlobalTheory.UnipKill
