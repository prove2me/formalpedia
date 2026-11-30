-- Prove2me | Theorems.hex_47.hex_6c.Thm_Formalism_MainNotions_TwistedPlaces_log_lStar_le
-- name    : Formalism.MainNotions.TwistedPlaces.log_lStar_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:42.789826+00:00
-- url     : https://prove2.me/theorems/476cc094-4096-5ed3-b483-8e0e3a79b99b
-- title:
--   Twisted Places: log l Star le
-- statement:
--   The Twisted Places construction uses the log l Star le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L302-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L302-L305

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.log_lStar_le : Real.log (lStar L) ≤ large₂ L := by sorry
