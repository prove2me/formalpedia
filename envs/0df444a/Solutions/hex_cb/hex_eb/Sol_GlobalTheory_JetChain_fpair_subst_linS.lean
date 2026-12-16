-- Prove2me | solution 1 for GlobalTheory.JetChain.fpair_subst_linS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:50.192002+00:00
-- url     : https://prove2.me/submissions/7e380083-8698-4ef1-b6aa-08d900294b9f

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_98.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetMapFrameEqApplyQAdaptedCoordinates
import Theorems.hex_60.hex_91.Thm_GlobalTheory_JetChain_fpair_add_left
import Theorems.hex_ac.hex_f1.Thm_GlobalTheory_JetChain_fpair_C_mul
import Theorems.hex_e8.hex_9d.Thm_GlobalTheory_JetChain_fpair_sum_left
import Theorems.hex_39.hex_cd.Thm_GlobalTheory_JetChain_fpair_sum_right
import Theorems.hex_4b.hex_fc.Thm_GlobalTheory_JetChain_fpair_mul_C_right
import Theorems.hex_a2.hex_15.Thm_GlobalTheory_JetChain_fpair_C
import Theorems.hex_04.hex_16.Thm_GlobalTheory_JetChain_fpair_mul_X
import Theorems.hex_ba.hex_bf.Thm_GlobalTheory_JetChain_hasSubst_linS
import Theorems.hex_62.hex_c4.Thm_GlobalTheory_JetChain_pderiv_linS
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_JetChain_constantCoeff_subst_linS
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_d2.hex_89.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_pderiv_subst
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_7b.hex_25.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_pderiv_subst
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_e7.hex_ef.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_pderiv_subst
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_e4.hex_79.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_pderiv_subst
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.JetChain
variable {σ κ K : Type} [CommRing K] [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
namespace GlobalTheory.JetChain
theorem _root_.solution (c : σ → κ → K) (Q : MvPolynomial κ K) (F : MvPowerSeries σ K) :
    fpair Q (MvPowerSeries.subst (linS c) F) =
      fpair (MvPolynomial.aeval (fun j : κ => ∑ k : σ, MvPolynomial.C (c k j) * MvPolynomial.X k) Q) F := by
  induction Q using MvPolynomial.induction_on generalizing F with
  | C r => rw [MvPolynomial.aeval_C, fpair_C, MvPolynomial.algebraMap_eq, fpair_C, constantCoeff_subst_linS]
  | add p q hp hq => rw [fpair_add_left, hp, hq, map_add, fpair_add_left]
  | mul_X p j ih =>
    rw [fpair_mul_X, Formalism.MainNotions.ModuliIntegralCharts.H1.ExpTieAlg.pderiv_subst (hasSubst_linS c), fpair_sum_right]
    simp_rw [pderiv_linS, fpair_mul_C_right, ih, ← fpair_mul_X]
    rw [map_mul, MvPolynomial.aeval_X, Finset.mul_sum, fpair_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm _ (MvPolynomial.C _), mul_assoc, fpair_C_mul, mul_comm]
end GlobalTheory.JetChain
