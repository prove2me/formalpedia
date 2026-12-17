-- Prove2me | Theorems.hex_2b.hex_58.Thm_GlobalTheory_TopFlip_zeta_flip
-- name    : GlobalTheory.TopFlip.zeta_flip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:51:48.910481+00:00
-- url     : https://prove2.me/theorems/2b580f5f-d5fa-5d5f-9fe3-cebc679256c2
-- title:
--   Top Flip: zeta flip
-- statement:
--   The Top Flip construction uses the zeta flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotMemOfStanding.lean#L197-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotMemOfStanding.lean#L197-L212

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_0e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSBOfIsNatDatum
import Definitions.hex_23.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedChartThroughWCoordinateStatement
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStandingTripleThetaFirstStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceHalvesEqLinearModelLagrangiansStatement
import Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedModelVacuumEqIntegralMatrixIndicatorStatement
import Definitions.hex_38.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedModelVacuumEqSmulIntegralMatrixIndicatorStatement
import Definitions.hex_2b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFrameLocalCompactMembershipStatement
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigZetaIntegralEqSmulSmallZetaIntegralOfIntegralStatement
import Definitions.hex_0d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralStandardPairFirstEqSecondStatement
import Definitions.hex_2c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairMemSchwartzBruhatOfConductorExponentStatement
import Definitions.hex_5d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemOfStanding
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_14.hex_bc.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_one
import Theorems.hex_64.hex_0d.Thm_GlobalTheory_DatumLaw_Pat_block
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_a7.hex_be.Thm_GlobalTheory_ExportSeries_HarmInj_Eig_one
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_dc.hex_37.Thm_GlobalTheory_FourthRootStd_hst
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_HeckeParts_RInv_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_80.hex_1c.Thm_GlobalTheory_LamTie_TeichTriv_one
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_b3.hex_0b.Thm_GlobalTheory_SymLevelMul_block
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_ec.hex_dc.Thm_GlobalTheory_UnipMean_Sc_one
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_ZH_FibTorus_block
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e0.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RgD_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopFlip
variable {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {μ₀ : T}

theorem GlobalTheory.TopFlip.zeta_flip (hL : L.Is μ₀) (W : G.Weil) {t : T} (i j : Fin D.R.m) (hst : SquareStanding G t) {w : Pl D.host.E}
    (hw : w ∈ locPl G t) : levVol G t i j w ≠ 0 ∧ ∀ n Φ, depthAt G w ≤ n → IsNatDatum (unifAt w) n Φ →
      zetaA G t i j w (fourierSum (psiAt W w)⁻¹ (unifAt w) n (Assignment.one.block _ _)ᶜ (flipAt W t i j w n Φ)) =
        ((levVol G t i j w : ℝ) : ℂ)⁻¹ • zetaB G t i j w (fourierSum (psiAt W w) (unifAt w) n (Assignment.one.block _ _) Φ) := by sorry
