-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.uniform_restriction_of_energy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:24.526614+00:00
-- url     : https://prove2.me/submissions/60a89de0-7975-4551-a703-9665a3385bca

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_ae.hex_64.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_HilbertSchmidtDiagonalInvariant
import Definitions.hex_a4.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmplitudeBoundsAllChoicesUniform
import Definitions.hex_47.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinJF
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_94.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBTheta
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Definitions.hex_d0.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjClosed
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_3f.hex_74.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfEnergy
import Theorems.hex_f1.hex_ca.Thm_Formalism_MainStatements_RowRest_norm_eq
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_04.hex_f8.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_rd_pos
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_84.hex_11.Thm_Formalism_L2_SG_Pf_AmpWinGlob_K0_mem_covWin_of_locFactor_wuBessel
import Theorems.hex_ea.hex_b0.Thm_Formalism_L2_SG_Pf_AmpWinJF_levelVolume_pos
import Theorems.hex_0a.hex_c4.Thm_Formalism_L2_SG_Pf_BDat_card_Tau
import Theorems.hex_d1.hex_03.Thm_Formalism_L2_SG_Pf_LocF_locFactor_holds
import Theorems.hex_12.hex_f2.Thm_Formalism_L2_SG_Pf_LoopBCovN_covN_pos
import Theorems.hex_f8.hex_81.Thm_Formalism_L2_SG_Pf_LoopBCovN_covWinN_of
import Theorems.hex_34.hex_68.Thm_Formalism_L2_SG_Pf_LoopBCovN_eN_le
import Theorems.hex_4b.hex_59.Thm_Formalism_L2_SG_Pf_LoopBCovN_rdE_ge_one
import Theorems.hex_6f.hex_6a.Thm_Formalism_L2_SG_Pf_LoopBTheta_normWin_one
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_SG_Pf_admitted_c0
import Theorems.hex_61.hex_7e.Thm_Formalism_L2_SG_ThmSOwn_gap_hypothesis_of_hypotheses
import Theorems.hex_84.hex_2e.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_ooQuot_of_nuQPin
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a1.hex_e6.Thm_Formalism_MainStatements_RowRest_kpl_pos
import Theorems.hex_a4.hex_38.Thm_Formalism_MainStatements_RowRest_kpl_pow
import Theorems.hex_d4.hex_a6.Thm_Formalism_MainStatements_RowRest_rd_pos
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.RealObj Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.ThmBChain6
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainStatements.RowRest
theorem _root_.solution (hF : LoopBCovN.CovNFormula) (hU : UniqOfPin) (hE : EnergyFin) : AmplitudeBoundsAllChoicesUniform := by
  intro Cg cb Cw cT CT C0
  obtain ⟨Cgs, CTs, -, -, a, b, hS⟩ := sizes_of_hypotheses Cg cb Cw cT CT C0
  refine ⟨1, 1, max a 29, max b 16, fun C' Cl h1 h3 D large₂ X Y u u' hc hb X0 ψ _ sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire
    hO ν hp => ?_⟩
  have hG : ConcreteSettingExists.GapHyp D :=
    ThmSOwn.gap_hypothesis_of_hypotheses hc.1.1 (le_trans (le_max_right _ _) h3) (le_trans (le_max_right _ _) h1)
  obtain ⟨-, hb16, hrd0, hrdb, -⟩ := hS C' Cl (le_trans (le_max_left _ _) h1) (le_trans (le_max_left _ _) h3) D large₂ X Y u u' hc
  have hv : 2 * D.host.v = D.host.rdE := by unfold Formalism.BasicNotions.Host.v; ring
  obtain ⟨-, -, hNI, -, -, -, hF1, hF2⟩ := hO
  have hP := hNI.1
  set B := bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq with hBdef
  have hc0 : 0 < B.c0 * B.c0' := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, p1, p2, p3, p4, -, -, p5, p6, -⟩ := hP
    exact mul_pos (div_pos (mul_pos p3 p1) p5) (div_pos (mul_pos p4 p2) p6)
  have hκ : 0 < MassDataConc.kapN D := by
    have hg : (0 : ℝ) < (Formalism.MainNotions.S.Lat.gS D : ℝ) := by
      have h0 := (D.host.g_prime 0).pos
      have h1 := (D.host.g_prime 1).pos
      unfold Formalism.MainNotions.S.Lat.gS
      positivity
    have := rd_pos D
    unfold MassDataConc.kapN
    positivity
  have hIC : B.IntC = IntC X u u' 1 := by
    show IntC X u u' 1 / MassDataConc.kapN D * kapU D = _
    unfold kapU
    rw [if_pos hκ, div_mul_cancel₀ _ hκ.ne']
  rw [hIC] at hF1
  rw [hv] at hF2 hrdb
  have hrd := rd_pos D
  have hIre : 0 ≤ Ire := by
    have h0 : 0 ≤ (B.c0 * B.c0')⁻¹ * IntC X u u' 1 := mul_nonneg (inv_nonneg.2 hc0.le) ENNReal.toReal_nonneg
    rw [hF1, hF2, ← mul_assoc, ← kpl_pow] at h0
    exact nonneg_of_mul_nonneg_right h0 (pow_pos (kpl_pos D) _) |> fun h => h
  have hb1 : (1 : ℝ) ≤ large₂.sc.b := by linarith
  have hrd1 : 1 ≤ D.host.rdE := hv ▸ LoopBCovN.rdE_ge_one D
  have he0 : 0 ≤ LoopBCovN.eN D := by unfold LoopBCovN.eN; positivity
  have hel := LoopBCovN.eN_le D
  refine ⟨hIre, 1, one_pos, LoopBTheta.normWin_one large₂ zero_le_one, fun Cc hB => ?_⟩
  have hLF := LocF.locFactor_holds hG Cc
  obtain ⟨νl, hpin, hQ⟩ := Formalism.L2.S.L6.UnitaryStandardVectors.ooQuot_of_nuQPin X u u' ν hp.2
  have hW : LoopTerm.CovWinN (Y := Y) Cc large₂ 1 u u' := by
    refine LoopBCovN.covWinN_of hF Cc large₂ zero_le_one ?_ u u'
    rw [hv]
    refine mul_le_mul (by nlinarith [sq_nonneg (D.R.m : ℝ)]) (Real.log_le_log hrd hrdb) (Real.log_nonneg hrd1)
      (by positivity)
  obtain ⟨hK0, hK1⟩ := AmpWinGlob.K0_mem_covWin_of_locFactor_wuBessel Cc u Y u' hLF hB (AmpWinJF.levelVolume_pos (X := X))
    (LoopBCovN.covN_pos hF one_pos Cc u u') hW
  refine ⟨⟨νl, hQ, hU D hG X 1 Cc hB u u' νl hpin⟩, hK0, hK1, fun sec hsec => ?_⟩
  rw [norm_eq Y Cc hB hLF u u' (hE D hG X u u') (c := B.c0) (c' := B.c0') rfl rfl hc0.ne' hF1 hF2 hsec]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hIre)
  rw [hF D X Y 1 Cc u one_pos, hF D X Y 1 Cc u' one_pos, one_mul, hv, D.what₂.card_Tau, ← pow_add, ← Real.rpow_natCast,
    ← Real.rpow_mul hrd.le]
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  refine (Real.rpow_le_rpow hrd.le hrdb (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hb1 ?_)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hel hf0]
end Formalism.MainStatements.RowRest
