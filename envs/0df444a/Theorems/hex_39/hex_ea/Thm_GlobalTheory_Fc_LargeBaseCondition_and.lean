-- Prove2me | Theorems.hex_39.hex_ea.Thm_GlobalTheory_Fc_LargeBaseCondition_and
-- name    : GlobalTheory.Fc.LargeBaseCondition.and
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:34:13.464625+00:00
-- url     : https://prove2.me/theorems/39ea4355-0450-5242-a7f9-ae7fcad573b9
-- title:
--   Large Base Condition: and
-- statement:
--   The Large Base Condition construction uses the and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/EventuallyAllScaleContextsAndOfBoth.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/EventuallyAllScaleContextsAndOfBoth.lean#L48-L50

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_Fc_EvP_and
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_Fc_ParEv_and
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_Fc_RowE_and
import Theorems.hex_00.hex_83.Thm_GlobalTheory_Fc_Row_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R R' : V4.Slot} {Bd : BdT} {Lk : LkT Bd}

theorem GlobalTheory.Fc.LargeBaseCondition.and (h : LargeBaseCondition KP Q R) (h' : LargeBaseCondition KP Q R') : LargeBaseCondition KP Q (sAnd R R') := by sorry
