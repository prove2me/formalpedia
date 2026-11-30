-- Prove2me | Theorems.hex_00.hex_86.Thm_Bl_FirstBlockLemmaI_goal1
-- name    : Bl.FirstBlockLemmaI.goal1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:27:13.652605+00:00
-- url     : https://prove2.me/theorems/0086e361-0156-51fd-8eb2-2fb91f9079bf
-- title:
--   First Block Lemma I: goal1
-- statement:
--   The First Block Lemma I construction uses the goal1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/FirstBlockLemmaI/Imports.lean#L5-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/FirstBlockLemmaI/Imports.lean#L5-L14

import Mathlib
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.FirstBlockLemmaI

theorem Bl.FirstBlockLemmaI.goal1 :
  ∀ {R : Type} [inst : CommRing.{0} R] {u z : R},
  IsUnit.{0} u → Membership.mem.{0, 0} (Ideal.jacobson.{0} Bot.bot.{0}) z → IsUnit.{0} (HAdd.hAdd.{0, 0, 0} u z) := by sorry
