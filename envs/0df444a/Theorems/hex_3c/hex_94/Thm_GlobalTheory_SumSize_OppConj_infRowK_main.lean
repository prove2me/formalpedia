-- Prove2me | Theorems.hex_3c.hex_94.Thm_GlobalTheory_SumSize_OppConj_infRowK_main
-- name    : GlobalTheory.SumSize.OppConj.infRowK_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:19:06.929055+00:00
-- url     : https://prove2.me/theorems/3c9490fa-be3e-50f1-8de4-cf403835ec50
-- title:
--   Opp Conj: inf Row K main
-- statement:
--   The Opp Conj construction uses the inf Row K main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteRowOfDictionaryDepth.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteRowOfDictionaryDepth.lean#L13-L14

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_9c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPlInvolutive
import Definitions.hex_96.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandardStatement
import Definitions.hex_7f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.SumSize.OppConj
open GlobalTheory GlobalTheory.SumSize GlobalTheory.SumSize.OppConj

theorem GlobalTheory.SumSize.OppConj.infRowK_main : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → InfRowK := by sorry
