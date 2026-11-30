-- Prove2me | Theorems.hex_21.hex_7a.Thm_Formalism_MainNotions_TwistedPlaces_GP_le
-- name    : Formalism.MainNotions.TwistedPlaces.GP_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:25.606041+00:00
-- url     : https://prove2.me/theorems/217ad3d9-8341-587c-9cb5-dc4024626995
-- title:
--   Twisted Places: GP le
-- statement:
--   The Twisted Places construction uses the GP le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L190-L193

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

theorem Formalism.MainNotions.TwistedPlaces.GP_le (P : ParameterChoice' D L) : GP L ≤ 10 * L.sc.b' := by sorry
