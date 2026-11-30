-- Prove2me | Theorems.hex_0d.hex_8f.Thm_GlobalTheory_KerStd_bHyps_of_beStd
-- name    : GlobalTheory.KerStd.bHyps_of_beStd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:01.270725+00:00
-- url     : https://prove2.me/theorems/0d8f66c2-1627-5baa-85a8-1a3365613571
-- title:
--   Ker Std: b Hyps of be Std
-- statement:
--   The Ker Std construction uses the b Hyps of be Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardSeriesBConditionsLargePrime.lean#L145-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardSeriesBConditionsLargePrime.lean#L145-L182

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_90.hex_a1.Def_Formalism_GaussJetBounds_GaussJetProofs_Transfer
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Theorems.hex_d2.hex_2b.Thm_Formalism_DworkPowerSeriesWeights_Transfer_cc_of_noLow
import Theorems.hex_71.hex_52.Thm_Formalism_DworkPowerSeriesWeights_Transfer_cc_torus
import Theorems.hex_41.hex_50.Thm_Formalism_DworkPowerSeriesWeights_Transfer_constantCoeff_defectOne
import Theorems.hex_c3.hex_4a.Thm_Formalism_DworkPowerSeriesWeights_Transfer_constantCoeff_defectTwo
import Theorems.hex_64.hex_62.Thm_Formalism_DworkPowerSeriesWeights_Transfer_map_defectOne
import Theorems.hex_4c.hex_8b.Thm_Formalism_DworkPowerSeriesWeights_Transfer_map_defectTwo
import Theorems.hex_32.hex_dc.Thm_Formalism_DworkPowerSeriesWeights_Transfer_map_logExp
import Theorems.hex_5a.hex_a6.Thm_Formalism_DworkPowerSeriesWeights_Transfer_map_torus
import Theorems.hex_6c.hex_d8.Thm_Formalism_L2_Th1_D_B4_constantCoeff_defectOne
import Theorems.hex_ba.hex_97.Thm_Formalism_L2_Th1_D_B4_constantCoeff_defectTwo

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
open GlobalTheory GlobalTheory.KerStd
open Formalism.DworkPowerSeriesWeights (NoLowBidegree)
open Formalism.DworkPowerSeriesWeights.Transfer (map_defectOne map_defectTwo map_logExp constantCoeff_defectOne constantCoeff_defectTwo cc_of_noLow map_torus cc_torus)

theorem GlobalTheory.KerStd.bHyps_of_beStd : ∀ (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]), 5 ≤ l → 2 ≤ d →
    Even d → BeStd l d be → product_zeroth_first_parts.B1 l d be ∧ product_zeroth_first_parts.B2 l d be ∧ product_zeroth_first_parts.B3 l d be ∧ product_zeroth_first_parts.B4 l d be := by sorry
