-- Prove2me | Theorems.hex_17.hex_21.Thm_GlobalTheory_FunObj_SqNum_MeanValLow_vw_pow
-- name    : GlobalTheory.FunObj.SqNum.MeanValLow.vw_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:46:12.222966+00:00
-- url     : https://prove2.me/theorems/1721b244-2bdb-5a3e-97a8-1bc50d16b32f
-- title:
--   Mean Val Low: vw pow
-- statement:
--   The Mean Val Low construction uses the vw pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValuationGeOfIntegralAtPrime.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValuationGeOfIntegralAtPrime.lean#L45-L47

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_81.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationNormOverDegreeSmulEqAddValuation
import Definitions.hex_8c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationGeOfIntegralAtPrime
import Theorems.hex_a5.hex_0e.Thm_Formalism_DivisionValues_PlaceSumConjugation_vw_pow
import Theorems.hex_08.hex_b4.Thm_Formalism_DivisionValues_ReductionFirst_vw_pow
import Theorems.hex_53.hex_a9.Thm_Formalism_DivisionValues_StepBAux_vw_pow
import Theorems.hex_30.hex_3d.Thm_Formalism_PairingDivisionLocalBalance_vw_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.SqNum.MeanValLow
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.FunObj.SqNum.MeanValLow.vw_pow (w : Formalism.PairingDivisionLocalBalance.Pl K) (a : K) (n : ℕ) : Formalism.DivisionValues.vw w (a ^ n) = n * Formalism.DivisionValues.vw w a := by sorry
