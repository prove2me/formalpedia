-- Prove2me | solution 1 for GlobalTheory.ConeArchDecay.exists_bound_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:39:15.174593+00:00
-- url     : https://prove2.me/submissions/0324a2a7-24e0-4a37-885d-d4adadda72a0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThird
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_dd.hex_f2.Thm_GlobalTheory_DiffDecay_continuous_smul_semi
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeArchDecay
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ConeArchDecay
theorem _root_.solution {κ' : Type} [Fintype κ'] {e : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ' → AF F) → ℂ)}
    {g : (κ → Af F) → ℂ} (he : GlobalTheory.EvTame.HasTameExp e g) :
    ∃ q₀ : Seminorm ℂ (SInf F κ), Continuous q₀ ∧ ∀ y (h : SInf F κ), ‖e (pureA F h g) y‖ ≤ q₀ h := by
  obtain ⟨ι, _, P, k, hk, hP⟩ := he
  have hkb : ∀ j, ∃ C : ℝ, ∀ z, ‖k j z‖ ≤ C := fun j =>
    (hk j).1.continuous.bounded_above_of_compact_support (hk j).2
  choose C hC using hkb
  have hc : ∀ j, Continuous ((SchwartzMap.seminorm ℂ 0 0).comp (P j).toLinearMap : Seminorm ℂ (SInf F κ)) := fun j =>
    ((schwartz_withSeminorms ℂ (κ' → mixedEmbedding.mixedSpace F) ℂ).continuous_seminorm (0, 0)).comp (P j).continuous
  choose q hq hqe using fun j => continuous_smul_semi (C j) _ (hc j)
  have hsum : ∀ h, (∑ j, q j) h = ∑ j, q j h := fun h => by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Seminorm.add_apply, ih]
  refine ⟨∑ j, q j, ?_, fun y h => ?_⟩
  · rw [show (⇑(∑ j, q j) : SInf F κ → ℝ) = fun h => ∑ j, q j h from funext hsum]
    exact continuous_finset_sum _ fun j _ => hq j
  · rw [hsum, hP, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [hqe, pureA, norm_mul, mul_comm]
    exact mul_le_mul ((hC j _).trans (le_abs_self _)) (SchwartzMap.norm_le_seminorm ℂ (P j h) _) (norm_nonneg _)
      (abs_nonneg _)
end GlobalTheory.ConeArchDecay
