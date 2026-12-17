-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.witMv_of_positionMv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:26:59.297218+00:00
-- url     : https://prove2.me/submissions/627a1c3c-3b6c-47d8-8a3e-0216735d9ffd

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_8c.hex_07.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotGeoClFalse
import Definitions.hex_a8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLocalDataTransportDivision
import Definitions.hex_b8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConcreteSplitPrimeAutomorphicDataDivisionLatticeStatement
import Definitions.hex_7a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelTaylorSeriesPreservedDivisionLatticeChangeStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaAutomorphicWeilDataPreservedDivisionLatticeStatement
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionLocalDataPreservedDivisionLatticeChangeStatement
import Definitions.hex_f9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistsThetaLatticesPreservedDivisionChangeStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WitnessesPassAlongSetDivision
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_20.hex_3a.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_Used_dv
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_1a.hex_21.Thm_GlobalTheory_GLq_LabelModel_dv
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_ff.hex_12.Thm_GlobalTheory_Mem_Top_LayOfCore_isOver
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_4e.hex_f4.Thm_GlobalTheory_ShFam_FinalTheorems_isRec
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_47.hex_ca.Thm_GlobalTheory_T_concreteSplitPrimeAutomorphicData_divisionLatticeChange
import Theorems.hex_15.hex_87.Thm_GlobalTheory_T_divisionLocalData_preserved_divisionLatticeChange
import Theorems.hex_7c.hex_69.Thm_GlobalTheory_T_goodTwistsThetaLattices_preserved_divisionChange
import Theorems.hex_08.hex_1b.Thm_GlobalTheory_T_kernelTaylorSeries_preserved_divisionLatticeChange
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_T_thetaAutomorphicWeilData_preserved_divisionLatticeChange
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_ZH_TorsCrd_ker_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory.Mem.Db GlobalTheory.Mem.Top.Bl.WitTr
set_option maxHeartbeats 16000000
namespace GlobalTheory.Mem.Top.Bl
theorem _root_.solution : ∀ 𝒮 : Slots, PositionMv 𝒮 → WitMv 𝒮 := by
  intro 𝒮 hS K B f T w Z O x N h hE
  have hR := GlobalTheory.T.concreteSplitPrimeAutomorphicData_divisionLatticeChange K.s (w.D Z) x.col.Gt x.col.cmp x.col.g.herm x.col.g.forms N h x.col.isRec
  let col := columnLocalDataTransportDivision w Z N h x.col hR
  obtain ⟨k, hk⟩ := GlobalTheory.T.kernelTaylorSeries_preserved_divisionLatticeChange w Z x.col.toColT O.X O.Gy x.ker0 x.ker N h hE
  let n := nchTTr w Z N h x.n
  obtain ⟨dv⟩ := GlobalTheory.T.divisionLocalData_preserved_divisionLatticeChange w Z x.n O.X N h x.div
  obtain ⟨th⟩ := GlobalTheory.T.thetaAutomorphicWeilData_preserved_divisionLatticeChange w Z x.n O.th N h x.th
  obtain ⟨t, hobj, ⟨rx⟩, ⟨nx⟩, ⟨sx⟩, ⟨ox⟩⟩ := hS K B f T w Z O x N h (O.tr N h) rfl col n
  have hker : (⟨(O.tr N h).gatT, (O.tr N h).cmp, (O.tr N h).tw, (O.tr N h).ker⟩ : Σ (Gt : GatTies (w.D (setDivZ Z N h)))
      (cmp : LatCmp (w.D (setDivZ Z N h))) (tw : TwForms (w.D (setDivZ Z N h))), KerFam (w.D (setDivZ Z N h)) Gt cmp tw (O.tr N h).Gy) =
      ⟨col.Gt, col.cmp, w.tw (setDivZ Z N h), kerTr w Z N h x.ker0⟩ := by
    have e := congrArg (fun s : Σ (Gt : GatTies (w.D Z)) (cmp : LatCmp (w.D Z)) (tw : TwForms (w.D Z)), KerFam (w.D Z) Gt cmp tw O.Gy =>
      (⟨gatTr (D := w.D Z) N h s.1, cmpTr (D := w.D Z) N h s.2.1, twTr (D := w.D Z) N h s.2.2.1,
        fun u v g => { s.2.2.2 u v g with }⟩ : Σ (Gt : GatTies (w.D (setDivZ Z N h))) (cmp : LatCmp (w.D (setDivZ Z N h)))
          (tw : TwForms (w.D (setDivZ Z N h))), KerFam (w.D (setDivZ Z N h)) Gt cmp tw (O.tr N h).Gy)) x.ker_eq
    exact e
  have herr : (O.tr N h).errX = Formalism.L2.Herm.toErrXS col.full.1 := by
    show errTr (D := w.D Z) N h O.errX = _
    rw [x.errX]; rfl
  refine ⟨{
      isOver := x.isOver
      forced := x.forced
      Wt := x.Wt
      pin := x.pin
      coh := x.coh
      vol := x.vol
      col := col
      what₂ := t
      rx := rx
      lev := x.lev
      errX := herr
      n := n
      nx := nx
      sx := sx
      ker0 := kerTr w Z N h x.ker0
      ker_eq := hker
      ker := k
      div := dv
      th := th
      obj := hobj
      ox := ox
      real := { x.real with }
      dsig_eq := x.dsig_eq
      gauge := x.gauge
      good := GlobalTheory.T.goodTwistsThetaLattices_preserved_divisionChange (w.D Z) O.nch O.xd N h x.good }, hk⟩
end GlobalTheory.Mem.Top.Bl
