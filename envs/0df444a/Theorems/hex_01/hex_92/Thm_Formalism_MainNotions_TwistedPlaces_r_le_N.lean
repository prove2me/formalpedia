-- Prove2me | Theorems.hex_01.hex_92.Thm_Formalism_MainNotions_TwistedPlaces_r_le_N
-- name    : Formalism.MainNotions.TwistedPlaces.r_le_N
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:36.900524+00:00
-- url     : https://prove2.me/theorems/0192a350-98e0-54e7-b5c2-ad8cfc9d126a
-- title:
--   Twisted Places: r le N
-- statement:
--   The Twisted Places construction uses the r le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L68-L73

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
variable {D : D7}
variable (D)

theorem Formalism.MainNotions.TwistedPlaces.r_le_N : (D.R.r : ℝ) ≤ D.R.N D.R.m := by sorry
