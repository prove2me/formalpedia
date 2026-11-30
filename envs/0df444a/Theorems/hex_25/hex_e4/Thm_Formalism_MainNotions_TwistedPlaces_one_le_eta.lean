-- Prove2me | Theorems.hex_25.hex_e4.Thm_Formalism_MainNotions_TwistedPlaces_one_le_eta
-- name    : Formalism.MainNotions.TwistedPlaces.one_le_eta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:39:07.229124+00:00
-- url     : https://prove2.me/theorems/25e43edd-1abe-56f5-a0da-6d25308f25bc
-- title:
--   Twisted Places: one le eta
-- statement:
--   The Twisted Places construction uses the one le eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L137-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L137-L137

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
variable (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.one_le_eta (P : ParameterChoice' D L) : 1 ≤ L.etaSz := by sorry
