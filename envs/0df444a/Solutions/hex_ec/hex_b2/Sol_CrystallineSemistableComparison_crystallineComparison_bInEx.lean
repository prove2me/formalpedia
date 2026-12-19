-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.bInEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T08:26:06.363867+00:00
-- url     : https://prove2.me/submissions/eae05366-d6d2-4d81-8e40-b9e7752be51e

import Mathlib
import Definitions.hex_b5.hex_79.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_TUnit
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_94.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_BInEx
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat
import Theorems.hex_e5.hex_ed.Thm_CrystallineSemistableComparison_B_compat
import Theorems.hex_06.hex_a1.Thm_CrystallineSemistableComparison_B_main
import Theorems.hex_5c.hex_22.Thm_CrystallineSemistableComparison_GlueBL_lim_inj
import Theorems.hex_30.hex_bf.Thm_CrystallineSemistableComparison_GlueBL_lim_surj
import Theorems.hex_42.hex_72.Thm_CrystallineSemistableComparison_phi
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_CompanionTheory_BaseAcris_main
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_CompanionTheory_ContFn_main
import Theorems.hex_34.hex_80.Thm_GlobalTheory_CompanionTheory_ContUniv_main
import Theorems.hex_44.hex_9e.Thm_GlobalTheory_CompanionTheory_CrisCmp_main
import Theorems.hex_d6.hex_cc.Thm_GlobalTheory_CompanionTheory_DescTest_main
import Theorems.hex_33.hex_80.Thm_GlobalTheory_CompanionTheory_FilMul_main
import Theorems.hex_df.hex_a2.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_42.hex_21.Thm_GlobalTheory_CompanionTheory_PDAcyc_main
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_main
import Theorems.hex_74.hex_eb.Thm_GlobalTheory_CompanionTheory_ReesBasis_main
import Theorems.hex_bd.hex_a0.Thm_GlobalTheory_CompanionTheory_ReesDown_main
import Theorems.hex_c0.hex_df.Thm_GlobalTheory_CompanionTheory_ReesUp_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_17.hex_fd.Thm_GlobalTheory_CompanionTheory_TensCompl_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_CompanionTheory_TensOne_main
import Theorems.hex_88.hex_dd.Thm_GlobalTheory_CompanionTheory_ThetaEx_main
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_CompanionTheory_ThickHom_main
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_CompanionTheory_ThickLine_main
import Theorems.hex_34.hex_e1.Thm_GlobalTheory_CompanionTheory_TowerNI_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_PolynomialNormBound_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_Pst_NoLog_IsLogP_gal
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_d8.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_exists_periodT_eq_mu_mul_unit
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_7c.hex_2d.Thm_P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461
import Theorems.hex_db.hex_4a.Thm_P2M_CrystallineSemistableComparison_GlueB__atlas_of_6fb9db24c9c2
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_23.hex_1d.Thm_UpperTheory_Reformulated_B_Yra7_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
namespace CrystallineSemistableComparison.crystallineComparison
theorem _root_.solution : BInEx := by
  intro l _ K _ M hM j
  obtain ⟨d, hA⟩ := GlueB'.atlas_of hM
  obtain ⟨N, hN⟩ := B.main l d j
  obtain ⟨v, -, e⟩ := ACris.exists_periodT_eq_mu_mul_unit (K := ℂ_[l]) (p := l) (untilt_epsilon (p := l))
    untilt_frobeniusEquiv_symm_epsilon_ne_one
  have ht : tA l = (GlueBE.eps l).μ * v := by rw [GlueBE.eps_μ]; exact e
  have hC := B.compat l
  have hup := fun n : ℕ =>
    (hN (B.schFn M.p) (okToOC l K) (GlueBE.eps l) hA.some n).1 true
  refine ⟨⟨2 * N, fun y => ?_, fun x hx => ?_⟩, fun x n => ?_, fun g x n => ?_⟩
  · obtain ⟨x, hx⟩ := GlueBL.lim_surj (GlueB'.βS hC (B.schFn M.p) (okToOC l K) true j) _ v (tA l) N ht hup y
    exact ⟨x, fun n => congrArg (fun z => z.1 n) hx⟩
  · exact GlueBL.lim_inj (GlueB'.βS hC (B.schFn M.p) (okToOC l K) true j) _ v (tA l) N ht hup x (Subtype.ext (funext hx))
  · exact hC.phi (B.schFn M.p) (okToOC l K) n j _
  · exact hC.gal (B.schFn M.p) (okToOC l K) (IntermediateField.fixingSubgroupEquiv K g) (galOC_okToOC _) true n j _
end CrystallineSemistableComparison.crystallineComparison
