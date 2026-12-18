-- Prove2me | Theorems.hex_45.hex_2c.Thm_GlobalTheory_Fc_PeriodEntriesOverColumns_row_aPtTw_of_overCols
-- name    : GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPtTw_of_overCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:41:32.413749+00:00
-- url     : https://prove2.me/theorems/452cb3bc-e2b5-58b1-8663-563017c98c66
-- title:
--   Period Entries Over Columns: row a Pt Tw of over Cols
-- statement:
--   The Period Entries Over Columns construction uses the row a Pt Tw of over Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedChainEvaluationRationalIntegralBundlePoin.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedChainEvaluationRationalIntegralBundlePoin.lean#L13-L23

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPointRowAdmissibleTrueColumnsStatement
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainEvaluationRationalIntegralBundlePoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.PeriodEntriesOverColumns

theorem GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPtTw_of_overCols : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.TwistedPointAtBundlePoints Q Lk := by sorry
