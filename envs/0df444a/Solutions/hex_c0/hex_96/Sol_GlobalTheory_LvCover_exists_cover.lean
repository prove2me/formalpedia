-- Prove2me | solution 1 for GlobalTheory.LvCover.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:24:24.1263+00:00
-- url     : https://prove2.me/submissions/ad348b19-a935-448e-ab57-65e6f310708c

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_75.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelCoverWeightZeroStatement
import Definitions.hex_f9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelDividesStatement
import Definitions.hex_3b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCoverStatement
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsSide
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_fb.hex_eb.Thm_GlobalTheory_LvCover_GoodMap_comp
import Theorems.hex_3d.hex_ea.Thm_GlobalTheory_LvCover_dvd_side
import Theorems.hex_09.hex_4c.Thm_GlobalTheory_LvCover_dvd_top
import Theorems.hex_74.hex_2e.Thm_GlobalTheory_LvCover_intMap_finite
import Theorems.hex_3f.hex_66.Thm_GlobalTheory_LvCover_j_s_of_snd
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_2a.hex_6d.Thm_GlobalTheory_T_exists_good_map_level_cover_weight_zero
import Theorems.hex_b1.hex_3f.Thm_GlobalTheory_T_exists_good_map_level_divides
import Theorems.hex_bb.hex_91.Thm_GlobalTheory_T_exists_good_map_side_cover
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_7f.hex_97.Thm_P2M_GlobalTheory_LvCover_le_coeffF__5bb6b07fbc4a
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.LvCover
namespace GlobalTheory.LvCover
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l)
    (Z : ∀ (l : Level H) (c : Coeff l), (∀ p : ℕ, p.Prime → l.GoodAt p) → GMod (Xo l) c)
    (l₁ : Level H) (c₁ : Coeff l₁) (h₁ : ∀ p : ℕ, p.Prime → l₁.GoodAt p)
    (l₂ : Level H) (c₂ : Coeff l₂) (h₂ : ∀ p : ℕ, p.Prime → l₂.GoodAt p),
    ∃ (l : Level H) (c : Coeff l) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (b₁ : 𝓞 c₁.F →+* 𝓞 c.F) (b₂ : 𝓞 c₂.F →+* 𝓞 c.F)
      (r₁ : (Xo l).XF c ⟶ (Xo l₁).XF c₁) (r₂ : (Xo l).XF c ⟶ (Xo l₂).XF c₂)
      (_ : TwMap (RingEquiv.refl (𝓞 E)) (Z l c hg).oF.t (Z l₁ c₁ h₁).oF.t r₁)
      (_ : TwMap (RingEquiv.refl (𝓞 E)) (Z l c hg).oF.t (Z l₂ c₂ h₂).oF.t r₂),
      b₁.Finite ∧ b₂.Finite ∧ Function.Surjective r₁ ∧ Function.Surjective r₂ ∧
      r₁ ≫ (Z l₁ c₁ h₁).j ≫ (Z l₁ c₁ h₁).s = (Z l c hg).j ≫ (Z l c hg).s ≫ spMap b₁ ∧
      r₂ ≫ (Z l₂ c₂ h₂).j ≫ (Z l₂ c₂ h₂).s = (Z l c hg).j ≫ (Z l c hg).s ≫ spMap b₂ := by
  intro E _ _ _ H D Xo Z l₁ c₁ h₁ l₂ c₂ h₂
  haveI := (coeffTop c₁ c₂).fin
  obtain ⟨r₁, hr₁⟩ : ∃ r, GoodMap (le_coeffF₁ c₁ c₂) (Z (top l₁ l₂) (coeffTop c₁ c₂) h₁) (Z l₁ c₁ h₁) r := by
    by_cases hD : D.p + D.q = 0
    · exact GlobalTheory.T.exists_good_map_level_cover_weight_zero E H D hD _ _ _ _ _ _ _ _ _
    · exact GlobalTheory.T.exists_good_map_level_divides E H D (by omega) _ _ (dvd_top l₁ l₂) _ _ _ _ _ _ _
  obtain ⟨r₂, hr₂⟩ : ∃ r, GoodMap (le_coeffF₂ c₁ c₂) (Z (top l₁ l₂) (coeffTop c₁ c₂) h₁) (Z l₂ c₂ h₂) r := by
    by_cases hD : D.p + D.q = 0
    · exact GlobalTheory.T.exists_good_map_level_cover_weight_zero E H D hD _ _ _ _ _ _ _ _ _
    · obtain ⟨a, ha⟩ := GlobalTheory.T.exists_good_map_side_cover E H D l₁ l₂ (Xo _) (Xo (side l₁ l₂)) c₁ c₂ (Z _ _ h₁)
        (Z (side l₁ l₂) (coeffSide c₁ c₂) h₂)
      obtain ⟨b, hb⟩ := GlobalTheory.T.exists_good_map_level_divides E H D (by omega) _ _ (dvd_side l₁ l₂) (Xo _) (Xo l₂) (coeffSide c₁ c₂) c₂
        (le_coeffF₂ c₁ c₂) (Z (side l₁ l₂) (coeffSide c₁ c₂) h₂) (Z l₂ c₂ h₂)
      exact ⟨a ≫ b, ha.comp hb⟩
  obtain ⟨⟨m₁⟩, s₁, e₁⟩ := hr₁
  obtain ⟨⟨m₂⟩, s₂, e₂⟩ := hr₂
  exact ⟨top l₁ l₂, coeffTop c₁ c₂, h₁, intMap (le_coeffF₁ c₁ c₂), intMap (le_coeffF₂ c₁ c₂), r₁, r₂, m₁, m₂,
    intMap_finite _, intMap_finite _, s₁, s₂, j_s_of_snd _ _ _ _ e₁, j_s_of_snd _ _ _ _ e₂⟩
end GlobalTheory.LvCover
