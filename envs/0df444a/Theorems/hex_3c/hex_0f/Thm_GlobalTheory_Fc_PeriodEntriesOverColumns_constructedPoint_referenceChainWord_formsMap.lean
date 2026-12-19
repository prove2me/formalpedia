-- Prove2me | Theorems.hex_3c.hex_0f.Thm_GlobalTheory_Fc_PeriodEntriesOverColumns_constructedPoint_referenceChainWord_formsMap
-- name    : GlobalTheory.Fc.PeriodEntriesOverColumns.constructedPoint_referenceChainWord_formsMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:01.290733+00:00
-- url     : https://prove2.me/theorems/3c0faf2e-dab2-598a-b48b-c21a3af73241
-- title:
--   Period Entries Over Columns: constructed Point reference Chain Word forms Map
-- statement:
--   The Period Entries Over Columns construction uses the constructed Point reference Chain Word forms Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReferenceChainEvaluationBundlePointsOverColumnsA.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReferenceChainEvaluationBundlePointsOverColumnsA.lean#L12-L16

import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_7e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapAtEveryTrueColumnMemberStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_07.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsA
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
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.PeriodEntriesOverColumns

theorem GlobalTheory.Fc.PeriodEntriesOverColumns.constructedPoint_referenceChainWord_formsMap (Q : V4.Slot) (hQ : OverCols Q) (K : Ctx) (β : BPt K) (hq : β.Is Q) :
    ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 β.D u := by sorry
