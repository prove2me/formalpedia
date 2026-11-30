-- Prove2me | Theorems.hex_2a.hex_51.Thm_Formalism_MainNotions_TwistedPlaces_r_le_two_k
-- name    : Formalism.MainNotions.TwistedPlaces.r_le_two_k
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:02.560162+00:00
-- url     : https://prove2.me/theorems/2a51fd1b-f72b-535c-8360-d4978680306a
-- title:
--   Twisted Places: r le two k
-- statement:
--   The Twisted Places construction uses the r le two k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L56-L61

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

theorem Formalism.MainNotions.TwistedPlaces.r_le_two_k : (D.R.r : ℝ) ≤ 2 * D.R.k := by sorry
