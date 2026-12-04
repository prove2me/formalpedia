-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rowFormC_of_leaves3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:46:13.36648+00:00
-- url     : https://prove2.me/submissions/7a25c20e-681d-4744-89e6-61bffae93934

import Mathlib
import Definitions.hex_0d.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Regroup
import Definitions.hex_75.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohD
import Definitions.hex_12.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaVLift
import Definitions.hex_5f.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PointRegroupPf
import Definitions.hex_92.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LiftMassCHolds
import Definitions.hex_01.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LiftAtSome
import Definitions.hex_19.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabClosed
import Definitions.hex_e5.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActRow
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_d7.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SummableLogAlpD
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_73.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameAll
import Definitions.hex_bf.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictOut
import Definitions.hex_bb.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPfRat
import Definitions.hex_f9.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LiftPhaseAgreement
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_9c.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormRepX
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_34.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPf
import Definitions.hex_a8.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AutLzNonempty
import Definitions.hex_9c.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassAbs
import Definitions.hex_7f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsSumCPf
import Definitions.hex_7a.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsPt
import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Theorems.hex_78.hex_29.Thm_Formalism_L2_SG_Pf_ampValLowerC_of
import Theorems.hex_73.hex_fd.Thm_Formalism_L2_SG_Pf_ngFac_pos
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_42.hex_b3.Thm_Formalism_L2_SG_Closed_NeatKu_holds
import Theorems.hex_9a.hex_df.Thm_Formalism_L2_SG_LeadingMinorsNonvanishing_atSomeAll_holds
import Theorems.hex_b8.hex_d2.Thm_Formalism_L2_SG_MassDataConc_RhoTieC_holds
import Theorems.hex_96.hex_e9.Thm_Formalism_L2_SG_PairVal_massRows_pos
import Theorems.hex_85.hex_a7.Thm_Formalism_L2_SG_Pf_Act_liftIotaFree
import Theorems.hex_d8.hex_2e.Thm_Formalism_L2_SG_Pf_AlTieC_of_loc
import Theorems.hex_9c.hex_47.Thm_Formalism_L2_SG_Pf_Carrier_dual_frame_at_places
import Theorems.hex_5d.hex_e4.Thm_Formalism_L2_SG_Pf_FibreCounting_LiftMassC_holds
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_a3.hex_5a.Thm_Formalism_L2_SG_Pf_LiftCellVolume_LemmaVLiftC_holds
import Theorems.hex_79.hex_91.Thm_Formalism_L2_SG_Pf_LiftedPhaseAgreement_liftAtSomeC_holds
import Theorems.hex_e4.hex_58.Thm_Formalism_L2_SG_Pf_RelChar_relCharC_holds
import Theorems.hex_b0.hex_a3.Thm_Formalism_L2_SG_Pf_RowForm_ClassAbs_classAbsC_of
import Theorems.hex_1f.hex_cf.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_liftDecompC_of_atSome
import Theorems.hex_02.hex_fd.Thm_Formalism_L2_SG_Pf_RowForm_ScalT_scalTC_of
import Theorems.hex_bb.hex_28.Thm_Formalism_L2_SG_Pf_RowForm_classFrameC_all
import Theorems.hex_7a.hex_d2.Thm_Formalism_L2_SG_Pf_RowForm_classFrame_scl
import Theorems.hex_21.hex_cd.Thm_Formalism_L2_SG_Pf_RowForm_liftRowCohC_of_dict
import Theorems.hex_7d.hex_cc.Thm_Formalism_L2_SG_Pf_RowForm_normalFormC_all
import Theorems.hex_52.hex_aa.Thm_Formalism_L2_SG_Pf_RowForm_torsorC_of
import Theorems.hex_f5.hex_6f.Thm_Formalism_L2_SG_Pf_atPtRelevantC_holds
import Theorems.hex_da.hex_cc.Thm_Formalism_L2_SG_Pf_formula_transport_of_condition
import Theorems.hex_5f.hex_6b.Thm_Formalism_L2_SG_Pf_iotaDictC_holds
import Theorems.hex_75.hex_2b.Thm_Formalism_L2_SG_Pf_iotaRepC_holds
import Theorems.hex_ce.hex_c1.Thm_Formalism_L2_SG_Pf_latInj
import Theorems.hex_0d.hex_82.Thm_Formalism_L2_SG_Pf_latRowLat
import Theorems.hex_a9.hex_64.Thm_Formalism_L2_SG_Pf_latSurj
import Theorems.hex_d9.hex_e0.Thm_Formalism_L2_SG_Pf_liftAtSomeC_holds
import Theorems.hex_30.hex_05.Thm_Formalism_L2_SG_Pf_liftIotaC_of
import Theorems.hex_30.hex_9f.Thm_Formalism_L2_SG_Pf_rowFormC_of
import Theorems.hex_13.hex_e2.Thm_Formalism_L2_SG_Pf_rowRegroupC_of
import Theorems.hex_65.hex_63.Thm_Formalism_L2_SG_Pf_rowVecC_of
import Theorems.hex_ac.hex_2c.Thm_Formalism_L2_SG_Pf_sigRowsC_of
import Theorems.hex_26.hex_95.Thm_Formalism_L2_SG_RhoPf_massRows_pos
import Theorems.hex_9d.hex_be.Thm_Formalism_L2_SG_RowsAbsX_atPt_uniq
import Theorems.hex_a0.hex_d0.Thm_Formalism_L2_SG_WConst_atPt_totPos
import Theorems.hex_ed.hex_0e.Thm_Formalism_L2_SG_WConst_eligTotPos_holds
import Theorems.hex_68.hex_5b.Thm_Formalism_L2_SG_WConst_kapN_pos
import Theorems.hex_78.hex_f7.Thm_Formalism_L2_SG_WConst_pointRegroupC_of
import Theorems.hex_f1.hex_e5.Thm_Formalism_L2_SG_WConst_weightConstC_of
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm Formalism.L2.SG.Pf.RowForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
    (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
    (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
    (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ) (nc : ℝ)
    (hκ : Formalism.L2.SG.DataInst.RowLabel κ) (hi : ∀ v, i0 v = i0' v)
    (hPR : Formalism.L2.SG.RealObj.PtRepExists X u u' 1 i0 i0') (hNuP : Formalism.L2.SG.RealObj.NuQPin X u u' νq)
    (hk : 2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k)
    (hAbs : Formalism.L2.SG.TermOp.AbsConvT (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u'))
    (hg : ∀ i, 3 ≤ D.host.g i ∧ Formalism.L2.SG.LemmaN.Unram D.host.E (D.host.g i))
    (hPT : PhaseTieC X Y u u' κ) (hVP : Formalism.L2.SG.VolPin.VolumeOddGeneric)
    (hPH : Formalism.MainNotions.S.Lat.PrimeHyp D u (Formalism.MainNotions.S.Lat.Tu D u'))
    (hNR : Formalism.L2.SG.PairVal.NormRepExists D u u' (X.Fu u) (Y.what₂ u))
    (hVA : VIndepAtC X u u' i0 i0' νq 1)
    (hN : NcTieC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th
      (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q Y.M Y.δ i0 i0' νq nc)
    (hLT : Formalism.L2.SG.Pf.LocCP.LocTied D) (hV : 0 < X.volK2)
    (hc0 : 0 < (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th
        (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q Y.M Y.δ i0 i0' νq).c0 *
      (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th
        (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q Y.M Y.δ i0 i0' νq).c0')
    (hnc : 0 < nc) (hα : 0 < ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) :
    RowFormC X hb Y u u' X0 ψ sd C Th (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q Y.M Y.δ i0 i0' νq
      κ nc := by
  set vR := Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M with hvR
  have hDict : Formalism.L2.SG.Pf.IotaDictC := Formalism.L2.SG.Pf.iotaDictC_holds
  have hRC : Formalism.L2.SG.Pf.RelCharC := Formalism.L2.SG.Pf.RelChar.relCharC_holds
  have hAtS := Formalism.L2.SG.LeadingMinorsNonvanishing.atSomeAll_holds D X Y u u'
  have hTP : ∀ (t : Term D u u' (X.Fu u) (Y.what₂ u)) (w : Point D.host.E (D.R.rS + 1)), t.atPt w →
      Formalism.MainNotions.S.LocalSplitGroups.TotPos (Formalism.MainNotions.S.LocalSplitGroups.Gpt (D.mem u).A.T (D.mem u').A.T w) :=
    fun t w h => Formalism.L2.SG.WConst.atPt_totPos t w h
  have hCPU : Formalism.L2.SG.PairVal.CellPtUnique D u u' (X.Fu u) (Y.what₂ u) :=
    fun t w w' h h' => Formalism.L2.SG.RowsAbsX.atPt_uniq _ _ _ t.cls w w' h h'
  have hDF : DFrameAtS X u u' i0 i0' 1 := by
    have hi' : i0' = i0 := funext fun v => (hi v).symm
    subst hi'
    exact Formalism.L2.SG.Pf.Carrier.dual_frame_at_places X u u' 1 i0'
  have hFT : FormTranspC X Y u u' vR νq κ :=
    Formalism.L2.SG.Pf.formula_transport_of_condition X Y u u' νq κ hNuP hVP (fun i => (hg i).1) hPH hRC
      (RealDecompL.liftDecompC_of_atSome X Y u u' κ hAtS) (liftAtSomeC_holds X Y u u' κ) hNR hCPU
  have hScal : ScalTC X Y u u' κ :=
    Formalism.L2.SG.Pf.RowForm.ScalT.scalTC_of X Y u u' κ hκ (liftIotaC_of hDict X Y u u') hg
  have hCF : ClassFrameC X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq κ :=
    classFrameC_all X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq κ hAtS hTP hCPU hDF hPT hFT hVA hScal
      (Formalism.L2.SG.Pf.LiftCellVolume.LemmaVLiftC_holds X Y u u' κ) (atPtRelevantC_holds X Y u u') hV hc0.le
  have hNF : NormalFormC X Y u u' vR i0 i0' νq κ :=
    normalFormC_all X Y u u' vR i0 i0' νq κ hAtS hTP hCPU hDF hPT hFT
  have hscl : 0 < Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2 := by
    rw [classFrame_scl X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq hV]
    exact inv_pos.2 (Real.sqrt_pos.2 hc0)
  have hAV := ampValLowerC_of X Y u u' vR i0 i0' νq κ hNF (atPtRelevantC_holds X Y u u') hscl
  have hDictIff : IotaDictIff := fun D X Y u u' s₁ s₂ => hDict D X Y u u' s₁ s₂
  have hMass := Formalism.L2.SG.Pf.FibreCounting.LiftMassC_holds X Y u u'
  have hRR : RowRegroupC X Y u u' κ := rowRegroupC_of X Y u u' κ hAbs hScal
  have hIF : LiftIotaFreeC X Y u u' := fun s₁ s₂ _ h hr =>
    Formalism.L2.SG.Pf.Act.liftIotaFree (fun u'' => Formalism.L2.SG.Closed.NeatKu_holds X u'' Y.hK)
      Formalism.L2.SG.Pf.iotaRepC_holds u u' s₁ s₂ h hr
  have hTor : TorsorC X Y u u' vR i0 i0' νq κ :=
    torsorC_of X Y u u' vR i0 i0' νq κ hκ hIF hMass (liftRowCohC_of_dict X Y u u' hDictIff)
  have hCA : ClassAbsC X Y u u' vR i0 i0' νq κ :=
    Formalism.L2.SG.Pf.RowForm.ClassAbs.classAbsC_of X Y u u' vR i0 i0' νq κ hAbs hAV hMass
  have hS : SigRowsC X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq κ :=
    sigRowsC_of X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq κ hRR hCF hTor hCA hc0
  have hW : WeightConstC X Y u u' (nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) :=
    Formalism.L2.SG.WConst.weightConstC_of X Y u u' _ hPR (Formalism.L2.SG.WConst.eligTotPos_holds X Y u u')
  have hRV : RowVecC X Y u u' vR i0 i0' νq κ nc :=
    rowVecC_of X Y u u' vR i0 i0' νq κ nc hW (Formalism.L2.SG.WConst.pointRegroupC_of X Y u u' vR i0 i0' νq κ hCA)
      (Formalism.L2.SG.RhoPf.massRows_pos X Y u) (Formalism.L2.SG.WConst.kapN_pos (D := D)) (mul_pos hnc hα) (ngFac_pos D)
  have hR : RhoTieC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q Y.M Y.δ i0 i0' νq :=
    Formalism.L2.SG.MassDataConc.RhoTieC_holds X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq
      (Formalism.L2.SG.Pf.latRowLat X u) (Formalism.L2.SG.Pf.latInj X u) (Formalism.L2.SG.Pf.latSurj X u)
  have hA : AlTieC X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq :=
    Formalism.L2.SG.Pf.AlTieC_of_loc X hb Y u u' X0 ψ sd C Th _ Q Y.M Y.δ i0 i0' νq hLT hk
  exact rowFormC_of X hb Y u u' X0 ψ sd C Th vR Q Y.M Y.δ i0 i0' νq κ nc hS hRV hN hR hA hnc hα
    (Formalism.L2.SG.WConst.kapN_pos (D := D)) (Formalism.L2.SG.RhoPf.massRows_pos X Y u) (ngFac_pos D)
end Formalism.L2.SG.Pf
