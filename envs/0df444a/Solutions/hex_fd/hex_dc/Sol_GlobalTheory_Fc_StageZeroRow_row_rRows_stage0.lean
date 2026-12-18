-- Prove2me | solution 1 for GlobalTheory.Fc.StageZeroRow.row_rRows_stage0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:56:55.187585+00:00
-- url     : https://prove2.me/submissions/5cdc1e66-d735-42d4-84ae-fa03868e2c51

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_22.hex_78.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumPin
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_c6.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoicesAlt
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionSelectionEvaluation
import Definitions.hex_34.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualRowsOfClassSumsStatement
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualOntoOfMorePointsStatement
import Definitions.hex_4d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualL6OfLowerBoundStatement
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualSmallOfPartsStatement
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaNonvanishingStatement
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_f0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupAllUsedAtPart
import Theorems.hex_00.hex_d9.Thm_GlobalTheory_Fc_StageZeroRow_pDiv_at_part
import Theorems.hex_2e.hex_ca.Thm_P2M_GlobalTheory_Fc_StageZeroRow_evW_of_atAll__8042a6199e00
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_22.hex_68.Thm_Formalism_MainNotions_Pk_EvL_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1a.hex_98.Thm_GlobalTheory_BigTop_EvPt_and
import Theorems.hex_67.hex_ea.Thm_GlobalTheory_BigTop_Fun_Lf_and
import Theorems.hex_87.hex_fe.Thm_GlobalTheory_CovTop_EvTied_and
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_77.hex_db.Thm_GlobalTheory_EX_DQ_familyClass_sevenDuties_and_stableLattices
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_Fc_EvP_and
import Theorems.hex_39.hex_ea.Thm_GlobalTheory_Fc_LargeBaseCondition_and
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_Fc_ParEv_and
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_Fc_RowE_and
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_4c.hex_91.Thm_GlobalTheory_Fc_RowL_and
import Theorems.hex_00.hex_83.Thm_GlobalTheory_Fc_Row_and
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_12.hex_7e.Thm_GlobalTheory_Fc_row_rRows_of_parts
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_02.hex_30.Thm_GlobalTheory_Mem_Top_Bl_StepW_and
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_3f.hex_53.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_and
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_3a.hex_58.Thm_GlobalTheory_PtCore_PtFam_pt
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_6c.hex_1c.Thm_GlobalTheory_T_eventual_L6_of_lower_bound
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_T_eventual_onto_of_more_points
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_T_eventual_rows_of_class_sums
import Theorems.hex_3e.hex_36.Thm_GlobalTheory_T_eventual_small_of_parts
import Theorems.hex_96.hex_36.Thm_GlobalTheory_T_indefinite_scale_theta_nonvanishing
import Theorems.hex_d4.hex_1a.Thm_GlobalTheory_TwistField_OneMapOverL_pins
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_54.hex_b7.Thm_PI_SqfDivDeg_W_pt
import Theorems.hex_15.hex_0c.Thm_PI_WBL_Eventually_and
import Theorems.hex_44.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.StageZeroRow
namespace GlobalTheory.Fc.StageZeroRow
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.CasselmanWallach → GlobalTheory.Published.DiscreteSeriesClassification → GlobalTheory.BigOn.OntoX → GlobalTheory.BigTop.LamLow → ∀ (Q : V4.Slot) (Lk : LkT Bundle), R1.PeriodAdmissibilityAtBundlePoints Q Lk → R1.DivisorConditionAtBundlePoints Q Lk → RL.GoodReductionCondition Q Lk → S0.GeometricWeakCompatibility Q Lk → S0.CovolumeBound' Q Lk → S0.FunctorialityCondition Q Lk → RL.MultiplicityCondition' Q Lk → RL.KappaCondition Q Lk → RL.DifferentialCondition Q Lk → R1.RestRowsConditionAtBundlePoints DRS Q Lk := by
  intro hDS hHC hCR hCW hDC hOnto hLam Q Lk hPA hDiv hGood hGeo hL3 hFun hMi hKap hDf
  refine GlobalTheory.Fc.row_rRows_of_parts DRS Q Lk ?_ hMi hKap hDf
  refine (((((hPA.and hDiv).and hGood).and hGeo).and hL3).and hFun).imp fun 𝒜 σ hsel H => ?_
  obtain ⟨⟨⟨⟨⟨hpa, hdv⟩, hgd⟩, hall⟩, hl3⟩, hfun⟩ := H
  choose τ hτ using fun {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) x hx i => hall Fm hc x hx i
  let τ' : TieSel σ := fun Fm hc x hx i => τ Fm hc x hx i
  have hduty : ∀ (eps : ℝ) (Fm : FamP eps), 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm := fun _ Fm hc =>
    let ⟨_, _, h7, _⟩ := hsel Fm hc
    (DQ.familyClass_sevenDuties_and_stableLattices _ Fm h7).1
  have hiota : AtAll Ind.PIota 𝒜 (partSel σ τ') := fun Fm hc x hx i => (hτ Fm hc x hx i).1
  have hppa : AtAll Ind.PPA 𝒜 (partSel σ τ') := fun Fm hc x hx i => hpa Fm hc x hx i
  have hpdiv : AtAll Ind.PDiv 𝒜 (partSel σ τ') := fun Fm hc x hx i => pDiv_at_part _ (hdv Fm hc x hx i)
  have hcs : AtAll (fun D O c (b : Ind.Part D O c) => GlobalTheory.ExportPin.ClassSumPin b.pt ∧ b.pt.Ties) 𝒜 (partSel σ τ') :=
    fun Fm hc x hx i => ⟨(hτ Fm hc x hx i).2.1, (hτ Fm hc x hx i).2.2.1⟩
  have hrows : Ind.EvW Ind.PRows 𝒜 (partSel σ τ') := GlobalTheory.T.eventual_rows_of_class_sums hDS hHC hCR hCW 𝒜 (partSel σ τ') hppa hpdiv hgd hcs
  have hmore : Ind.EvW (fun _ _ _ b => GlobalTheory.BigOn.More b.pt) 𝒜 (partSel σ τ') :=
    evW_of_atAll' fun Fm hc x hx i => (hτ Fm hc x hx i).2.2.2
  refine ⟨τ', ?_, hl3, GlobalTheory.T.eventual_onto_of_more_points hOnto 𝒜 (partSel σ τ') hduty hrows hmore, GlobalTheory.T.eventual_L6_of_lower_bound hLam 𝒜 (partSel σ τ') hduty hrows, hfun⟩
  exact GlobalTheory.T.eventual_small_of_parts 𝒜 (partSel σ τ') (fun Fm hc x hx i =>
      GlobalTheory.T.indefinite_scale_theta_nonvanishing hDC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (partSel σ τ' Fm hc x hx i).B.Q (partSel σ τ' Fm hc x hx i).pins
        (hiota Fm hc x hx i)) hppa
end GlobalTheory.Fc.StageZeroRow
