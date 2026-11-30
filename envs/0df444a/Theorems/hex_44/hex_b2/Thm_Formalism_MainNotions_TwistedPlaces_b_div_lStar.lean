-- Prove2me | Theorems.hex_44.hex_b2.Thm_Formalism_MainNotions_TwistedPlaces_b_div_lStar
-- name    : Formalism.MainNotions.TwistedPlaces.b_div_lStar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:39:57.145156+00:00
-- url     : https://prove2.me/theorems/44b2ca6b-9111-556f-9f35-01e1a7e9356c
-- title:
--   Twisted Places: b div l Star
-- statement:
--   The Twisted Places construction uses the b div l Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L246-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L246-L252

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

theorem Formalism.MainNotions.TwistedPlaces.b_div_lStar : L.sc.b / lStar L ≤ Den L := by sorry
