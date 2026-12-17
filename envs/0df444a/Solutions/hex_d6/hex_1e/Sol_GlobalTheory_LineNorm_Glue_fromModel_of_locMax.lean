-- Prove2me | solution 1 for GlobalTheory.LineNorm.Glue.fromModel_of_locMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:39:26.164664+00:00
-- url     : https://prove2.me/submissions/9f0841c2-2802-4041-b397-e3b79cf5736e

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGeneratingStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_5e.hex_05.Thm_GlobalTheory_LineNorm_Glue_IsChart_pow
import Theorems.hex_72.hex_e6.Thm_GlobalTheory_LineNorm_Glue_hom_unique
import Theorems.hex_65.hex_2b.Thm_GlobalTheory_LineNorm_Glue_exists_normal_dominating_finset
import Theorems.hex_c7.hex_ab.Thm_GlobalTheory_LineNorm_Glue_isChart_of_dvd
import Theorems.hex_96.hex_ba.Thm_GlobalTheory_LineNorm_Glue_fromModel_of_charts
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_34.hex_86.Thm_GlobalTheory_FrameGen_hom_unique
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c2.hex_de.Thm_GlobalTheory_LevelQuotRep_hom_unique
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_e7.hex_25.Thm_GlobalTheory_T_exists_model_refinement_generating
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Glue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {Δ : Y.Dv} {t : Y.X → Y.Fnˣ} {φ : PtFn Y}
namespace GlobalTheory.LineNorm.Glue
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : GlobalTheory.TrueGeo.Model Y) (Δ : Y.Dv)
    (t : Y.X → Y.Fnˣ) (φ : PtFn Y), (∀ y, Δ.IsEqn y (t y)) → (∀ z, LocMax M t φ z) → FromModel Y Δ t φ := by
  intro F _ _ Y M Δ t φ ht h
  classical
  choose V d n s hz hs hφ using h
  choose N π V' hπ _ hz' hle hN using fun z => GlobalTheory.T.exists_model_refinement_generating F Y M Δ t (V z) (d z) (n z) (s z) z ht (hz z) (hs z)
  have : IsProper M.p := CommonModel.isProper_of_isProjOver M.ar.isProjOver
  have : CompactSpace M.X := QuasiCompact.compactSpace_of_compactSpace M.p
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover (fun z => (V' z : Set M.X))
    fun z => (V' z).isOpen.mem_nhds (hz' z)
  obtain ⟨P, σ, hP, hσ, hdom⟩ := exists_normal_dominating_finset M N S
  refine fromModel_of_charts ht P hP (∏ a ∈ S, d a) fun x => ?_
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (hS.ge (Set.mem_univ (σ x)))
  obtain ⟨τ, hτ⟩ := hdom a ha
  obtain rfl : σ = τ ≫ π a := hom_unique hσ (by rw [← Category.assoc, hτ, hπ])
  obtain ⟨i, W, hxW, hi, hg⟩ := hN a (τ x) hxa
  have hc := ((isChart_of_dvd ht (π a) (hπ a) (hs a) (hφ a) hi hg).pow ht
    ((∏ b ∈ S.erase a, d b : ℕ+) : ℕ)).pull τ hτ
  rw [← PNat.mul_coe, Finset.mul_prod_erase S d ha] at hc
  exact ⟨_, _, show τ x ∈ W ⊓ π a ⁻¹ᵁ V a from ⟨hxW, hle a hxa⟩, hc⟩
end GlobalTheory.LineNorm.Glue
