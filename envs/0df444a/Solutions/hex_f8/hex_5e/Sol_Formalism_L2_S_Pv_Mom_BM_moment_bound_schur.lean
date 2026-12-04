-- Prove2me | solution 1 for Formalism.L2.S.Pv.Mom.BM.moment_bound_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:01:33.930149+00:00
-- url     : https://prove2.me/submissions/1fb199f8-549e-4717-a9d3-a133d803f280

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_52.hex_15.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSplitLargeGapOfBesselBranching
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Theorems.hex_35.hex_10.Thm_P2M_Formalism_L2_S_Pv_Mom_BM_besselSchur__of_dec_c481284759bb
import Theorems.hex_cf.hex_4f.Thm_CompanionTheory_Lime_BM_atFormAdmOne
import Theorems.hex_c6.hex_80.Thm_CompanionTheory_Lime_BM_inputs
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_1c.hex_2f.Thm_Formalism_L2_SG_Pf_k_finite_smooth_bessel
import Theorems.hex_da.hex_5e.Thm_Formalism_L2_S_Pv_Mom_lowKOneAt_of_tieG
import Theorems.hex_9c.hex_b6.Thm_Formalism_L2_S_Pv_Mom_parameter_gap_family
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_86.hex_f3.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_dec_8612b0796c5c
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_b0.hex_71.Thm_P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_at_7ce34575fb80
import Theorems.hex_e0.hex_f9.Thm_PI_WBL_Eventually_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.S.Pv.Mom.BM
namespace Formalism.L2.S.Pv.Mom.BM
theorem _root_.solution (hJ : CompanionTheory.Lime.BM.UniqGap) (hBP : CompanionTheory.Lime.BM.BesselSplitLargeGap)
    (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) :
    Formalism.MainNotions.S.Pv.Mom.MomF' Fm Cg cb Cu cT CT C0 :=
  Formalism.MainNotions.S.Pv.Mom.momF'_of_schur_at Fm Cg cb Cu cT CT C0
    (fun Cn => Formalism.MainNotions.S.OwnEv.mono
      (fun C' Cl x i h => besselSchur'_of_dec hJ CompanionTheory.Lime.BM.inputs
        (CompanionTheory.Lime.BM.atFormAdmOne hJ) hBP hSI _ _ _ _ _ _ _ _ _ _ Cn h)
      (parameter_gap_family Fm Cg cb Cu cT CT C0 Cn))
    (fun Cn => Formalism.MainNotions.S.OwnEv.mono (fun C' Cl x i h => lowKOneAt_of_tieG _ _ _ _ _ _ _ _ _ _ Cn h)
      (parameter_gap_family Fm Cg cb Cu cT CT C0 Cn))
    Formalism.L2.SG.Pf.k_finite_smooth_bessel
end Formalism.L2.S.Pv.Mom.BM
