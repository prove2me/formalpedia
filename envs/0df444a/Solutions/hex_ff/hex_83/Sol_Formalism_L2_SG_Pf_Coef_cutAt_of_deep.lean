-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.cutAt_of_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:53.369102+00:00
-- url     : https://prove2.me/submissions/f933e324-88e4-47d6-94c6-86f374dd4886

import Definitions.hex_da.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefCutAt
import Definitions.hex_5e.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormRepChange
import Definitions.hex_9a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FibSumOf
import Definitions.hex_70.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LamOfTermScal
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFull
import Definitions.hex_09.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolCut
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_73.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OneSmulApply
import Definitions.hex_86.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFstar
import Definitions.hex_86.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountHoldsAll
import Definitions.hex_4e.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefXiTyped
import Definitions.hex_af.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupFunHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Definitions.hex_8b.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolFin
import Definitions.hex_71.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeNormalizedOne
import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseG
import Definitions.hex_2b.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEFinal
import Definitions.hex_b0.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerInCongruenceHolds
import Definitions.hex_54.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GaPlusThHolds
import Definitions.hex_8f.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupFinal
import Definitions.hex_d4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OrbitStabilizerIndexHolds
import Definitions.hex_25.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApprox
import Definitions.hex_f8.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefCutDeep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_07.hex_b0.Thm_Formalism_L2_SG_Closed_TermEqIff_holds
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_22.hex_35.Thm_Formalism_L2_SG_Closed_TermStable_holds
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_GaPlusTh_holds
import Theorems.hex_e4.hex_d6.Thm_Formalism_L2_SG_Pf_Coef_cutAt_of_leaves
import Theorems.hex_40.hex_c5.Thm_Formalism_L2_SG_Pf_Coef_densTh_of_ga
import Theorems.hex_10.hex_67.Thm_Formalism_L2_SG_Pf_Coef_local_phase_typed_places
import Theorems.hex_f0.hex_13.Thm_Formalism_L2_SG_Pf_FibPart_fibSum_of
import Theorems.hex_8e.hex_15.Thm_Formalism_L2_SG_Pf_FibPart_sumFr_of
import Theorems.hex_43.hex_79.Thm_Formalism_L2_SG_Pf_FibQ_tupFun_holds
import Theorems.hex_fc.hex_97.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_frGlob_of_fstar
import Theorems.hex_bc.hex_95.Thm_Formalism_L2_SG_Pf_PCountEx_exist_holds
import Theorems.hex_a9.hex_97.Thm_Formalism_L2_SG_Pf_PCount_intGenP_holds
import Theorems.hex_04.hex_e2.Thm_Formalism_L2_SG_Pf_PCount_normRepExists_ctx
import Theorems.hex_6c.hex_2e.Thm_Formalism_L2_SG_Pf_PCount_partnerCount_holds_all
import Theorems.hex_8d.hex_9f.Thm_Formalism_L2_SG_Pf_PCount_tau_one_holds
import Theorems.hex_62.hex_08.Thm_Formalism_L2_SG_Pf_ProdEApprox_approxC
import Theorems.hex_52.hex_ac.Thm_Formalism_L2_SG_Pf_ProdE_prodE_CZ_of_approxC
import Theorems.hex_8b.hex_5d.Thm_Formalism_L2_SG_Pf_TupFinal_repAtTup_of_stab
import Theorems.hex_eb.hex_9e.Thm_Formalism_L2_SG_Pf_TupOrb_orbZT_holds
import Theorems.hex_8a.hex_8e.Thm_Formalism_L2_SG_Pf_ZsVolAsm_volIdxProd_of_prodE
import Theorems.hex_c4.hex_85.Thm_Formalism_L2_SG_Pf_ZsVolFin_finR
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_43.hex_cf.Thm_norm_representative_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    {δ : ∀ p : PlF D, (D.s.atP p).Fp} {L : CntLocal.LocSp D M} {u u' : D.what₂.Word}
    {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
    (hsig : (VS D).SigOK) (hA : ∀ p, Agree δ M p) (hc : (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2])
    (hP : PrimeHyp D u (Tu D u')) (hrows : IsRowReps D F0 what₂)
    (hst : ProdEP2Cut.StepsU M δ u u' F0 what₂)
    (hSA : TupGlob.StabApprox ⟨δ, M, hA⟩ u u')
    (hFS : FrameGlobalPatching.FStarC ⟨δ, M, hA⟩ u u' F0 what₂) :
    CutAt M δ L u u' F0 what₂ := by
  have hRA : FibPart.RepAtTup M δ u u' F0 what₂ := TupFinal.repAtTup_of_stab ⟨δ, M, hA⟩ u u' F0 what₂ hSA
  have hTF := FibQ.tupFun_holds M δ u u' F0 what₂
  have hOZ := TupOrb.orbZT_holds M δ u u' F0 what₂
  have hfin : ∀ Λ ∈ what₂, ∀ Z : PairVal.MatR D, CntLocal.cntE (CntLocal.Tn u') F0 Λ Z ≠ ⊤ :=
    fun Λ hΛ Z => ZsVolFin.finR D u u' F0 what₂ hrows Z Λ hΛ
  have hN : PairVal.NormRepExists D u u' F0 what₂ := PCount.normRepExists_ctx ⟨hc, hrows, hP⟩
  have hM : Formalism.L2.SG.Pf.NormRepMove D u u' :=
    norm_representative_move D u u' (Formalism.L2.SG.Closed.TermStable_holds D u u') (Formalism.L2.SG.Closed.TermEqIff_holds D u u')
      (Formalism.L2.SG.Closed.TermFun_holds D u u') hP hsig
  exact cutAt_of_leaves hA hc hP hrows hN hM (local_phase_typed_places hA) (ZsVolAsm.volIdxProd_of_prodE M δ u u' F0 what₂ hP
      (ProdE.prodE_CZ_of_approxC M δ u u' F0 what₂ (ProdEApprox.approxC M δ u u' F0 what₂) hst))
    (fun _ => PCountEx.exist_holds hA u u')
    (fun _ => FibPart.sumFr_of M δ hTF hRA hOZ hA hc hP hN hrows hfin)
    (fun _ => FrameGlobalPatching.frGlob_of_fstar hFS) (PCount.intGenP_holds ⟨δ, M, hA⟩) PCount.tau_one_holds
    (PCount.partnerCount_holds_all ⟨δ, M, hA⟩)
    (FibPart.fibSum_of M δ hTF hRA hOZ) (densTh_of_ga (SplitCoefficientComponents.GaPlusTh_holds M δ u u'))
end Formalism.L2.SG.Pf.Coef
