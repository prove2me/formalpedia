-- Prove2me | Theorems.hex_24.hex_89.Thm_GlobalTheory_RhoLowProof_vw_pow
-- name    : GlobalTheory.RhoLowProof.vw_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:42.703611+00:00
-- url     : https://prove2.me/theorems/2489b760-bf1b-573a-8545-05fab5d990cf
-- title:
--   Rho Low Proof: vw pow
-- statement:
--   The Rho Low Proof construction uses the vw pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LValueRatioLowerBoundGauge.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LValueRatioLowerBoundGauge.lean#L63-L66

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationGeOfIntegralAtPrimeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaValuesAtNegIntUniqueStatement
import Definitions.hex_58.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuTwistedTupleIsCMValueHeckeCharacterStatement
import Definitions.hex_dc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlacesUnderSplitCoprimeConductorStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuTwistedTupleRamifiedAtTwistPlaceStatement
import Definitions.hex_7d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlacesUnderPrimeNotMemOfNormCoprimeStatement
import Definitions.hex_91.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LValueRatioLowerBoundGauge
import Theorems.hex_a5.hex_0e.Thm_Formalism_DivisionValues_PlaceSumConjugation_vw_pow
import Theorems.hex_08.hex_b4.Thm_Formalism_DivisionValues_ReductionFirst_vw_pow
import Theorems.hex_53.hex_a9.Thm_Formalism_DivisionValues_StepBAux_vw_pow
import Theorems.hex_30.hex_3d.Thm_Formalism_PairingDivisionLocalBalance_vw_pow
import Theorems.hex_17.hex_21.Thm_GlobalTheory_FunObj_SqNum_MeanValLow_vw_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.CMVal
open Formalism.DivisionValues (vw)
open GlobalTheory GlobalTheory.RhoLowProof

theorem GlobalTheory.RhoLowProof.vw_pow {K : Type} [Field K] [NumberField K] (w : Formalism.PairingDivisionLocalBalance.Pl K) {z : K} (hz : z ≠ 0) (n : ℕ) :
    vw w (z ^ n) = n * vw w z := by sorry
