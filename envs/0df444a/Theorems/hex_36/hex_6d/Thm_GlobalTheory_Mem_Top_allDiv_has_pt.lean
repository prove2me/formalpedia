-- Prove2me | Theorems.hex_36.hex_6d.Thm_GlobalTheory_Mem_Top_allDiv_has_pt
-- name    : GlobalTheory.Mem.Top.allDiv.has_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:54:25.034798+00:00
-- url     : https://prove2.me/theorems/366defd3-6e3a-5802-9bc4-863f16a8136f
-- title:
--   all Div: has pt
-- statement:
--   The all Div construction uses the has pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L102-L103

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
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

theorem GlobalTheory.Mem.Top.allDiv.has_pt {QO : ∀ D : D7, Obj2 D → Prop} {C : FC} {D : D7} {Y : Lay D} (H : allDiv QO D Y) (p : LedPart C Y) :
    p.pt.Has (pointPropertyOfObjects QO) := by sorry
