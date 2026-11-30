-- Prove2me | Theorems.hex_3e.hex_7f.Thm_GlobalTheory_Mem_Top_allDiv_ofPt_pt
-- name    : GlobalTheory.Mem.Top.allDiv.ofPt_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:40.101289+00:00
-- url     : https://prove2.me/theorems/3e7fc400-aa23-5ffa-a5d3-c6ce617ca8d1
-- title:
--   all Div: of Pt pt
-- statement:
--   The all Div construction uses the of Pt pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L105-L106

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Theorems.hex_ad.hex_9f.Thm_GlobalTheory_EX_OB_LedPart_ofPt_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField

theorem GlobalTheory.Mem.Top.allDiv.ofPt_pt {QO : ∀ D : D7, Obj2 D → Prop} {C : FC} {D : D7} {Y : Lay D} (H : allDiv QO D Y) (p : LedPart C Y) :
    QO p.pt.D (ofObj (Obj.ofPt p.pt)) := by sorry
