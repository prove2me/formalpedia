-- Prove2me | Theorems.hex_1b.hex_81.Thm_Formalism_MainNotions_TwistedPlaces_jA_le
-- name    : Formalism.MainNotions.TwistedPlaces.jA_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:30.585506+00:00
-- url     : https://prove2.me/theorems/1b8191bf-969b-5687-9b8d-d08af5c176f9
-- title:
--   Twisted Places: j A le
-- statement:
--   The Twisted Places construction uses the j A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L898-L917
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L898-L917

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

theorem Formalism.MainNotions.TwistedPlaces.jA_le (l : ℕ) (hl : 5 ≤ l) (hA : 1 ≤ lA L) : (jA L l : ℝ) + 1 ≤ 3 + Real.log (lA L) := by sorry
