-- Prove2me | Theorems.hex_0e.hex_51.Thm_GlobalTheory_SqTop_BotSmallProof_goodLevel
-- name    : GlobalTheory.SqTop.BotSmallProof.goodLevel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:30:20.475487+00:00
-- url     : https://prove2.me/theorems/0e51e544-67b1-5f87-a820-f62c1ba39251
-- title:
--   Bot Small Proof: good Level
-- statement:
--   The Bot Small Proof construction uses the good Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomRankSumLeTwoMulTotalRank.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomRankSumLeTwoMulTotalRank.lean#L34-L53

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f5.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvHasInfinityTypeCmType
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeightEqAbsInfType
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e6.hex_71.Def_Formalism_LocalToGlobal_UnitaryNorms_CharShare
import Definitions.hex_25.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomRankSumLeTwoMulTotalRank
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_07.hex_9c.Thm_Formalism_HC_Der_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.SqTop GlobalTheory.NormSum
open Formalism.L2.Host (HChar)
noncomputable section
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.BotSmallProof

theorem GlobalTheory.SqTop.BotSmallProof.goodLevel {D : D7} {T : Type} {L : LevCh D T} (P : Places L)
    (hsplit : ∀ p ∈ D.host.levelPrimes, D.host.cls p = .splitK) : GoodLevel D (levQ P) := by sorry
