-- Prove2me | Theorems.hex_19.hex_c5.Thm_Formalism_MainNotions_integersBaseMap_injective
-- name    : Formalism.MainNotions.integersBaseMap_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:07:00.896282+00:00
-- url     : https://prove2.me/theorems/19c58482-bfc2-5903-be19-b3f14b4aafdd
-- title:
--   Main Notions: integers Base Map injective
-- statement:
--   The Main Notions construction uses the integers Base Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L33-L37

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField IsDedekindDomain Formalism.BasicNotions

theorem Formalism.MainNotions.integersBaseMap_injective (D : D7) : Function.Injective (integersBaseMap D) := by sorry
