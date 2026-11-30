-- Prove2me | Theorems.hex_1e.hex_25.Thm_Formalism_MainNotions_TwistedPlaces_lStar_gt
-- name    : Formalism.MainNotions.TwistedPlaces.lStar_gt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:38:41.052248+00:00
-- url     : https://prove2.me/theorems/1e253639-30fd-5341-b325-e5380d882b42
-- title:
--   Twisted Places: l Star gt
-- statement:
--   The Twisted Places construction uses the l Star gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L307-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L307-L311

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

theorem Formalism.MainNotions.TwistedPlaces.lStar_gt (P : ParameterChoice' D L) : L.sc.b' < lStar L := by sorry
