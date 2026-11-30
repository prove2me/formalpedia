-- Prove2me | Theorems.hex_21.hex_a9.Thm_GlobalTheory_KerStd_StdHyp_b3_of_noLowBidegree
-- name    : GlobalTheory.KerStd.StdHyp.b3_of_noLowBidegree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:35:59.473331+00:00
-- url     : https://prove2.me/theorems/21a992fb-9975-5544-8995-8bc1429b15dd
-- title:
--   Std Hyp: b3 of no Low Bidegree
-- statement:
--   The Std Hyp construction uses the b3 of no Low Bidegree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardSeriesBConditionsLargePrime.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardSeriesBConditionsLargePrime.lean#L47-L64

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_90.hex_a1.Def_Formalism_GaussJetBounds_GaussJetProofs_Transfer
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Theorems.hex_d5.hex_b2.Thm_Formalism_L2_Th1_D_TorusDerivation_coeff_subst_scale
import Theorems.hex_28.hex_c2.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_cobX_eq
import Theorems.hex_5d.hex_f7.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_cobY_eq
import Theorems.hex_3e.hex_ff.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_coeff_subst_rename
import Theorems.hex_20.hex_78.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_coeff_subst_scale
import Theorems.hex_c9.hex_69.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_hasSubst_XeV
import Theorems.hex_6b.hex_d1.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_jetLogG_cc
import Theorems.hex_a8.hex_ee.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_jetLog_rename
import Theorems.hex_ab.hex_2d.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_letterLog_cc
import Theorems.hex_39.hex_11.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_lw_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.StdHyp
open Formalism.DworkPowerSeriesWeights (BHyp NoLowBidegree degE degO letterLog mvExp de1 de2 Integral torus lw V2)
open Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality (eV coeff_subst_scale lw_twist cobX_eq cobY_eq jetLog_rename coeff_subst_rename
  hasSubst_XeV letterLog_cc jetLogG_cc)

theorem GlobalTheory.KerStd.StdHyp.b3_of_noLowBidegree (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l])
    (h : NoLowBidegree be) : product_zeroth_first_parts.B3 l d be := by sorry
