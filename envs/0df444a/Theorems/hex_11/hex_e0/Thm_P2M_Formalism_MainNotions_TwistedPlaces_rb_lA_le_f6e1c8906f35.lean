-- Prove2me | Theorems.hex_11.hex_e0.Thm_P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:03.572745+00:00
-- url     : https://prove2.me/theorems/11e09ec4-e904-5167-923f-40d02321bda9
-- title:
--   P2 M Formalism Main Notions Twisted Places rb l A le f6e1c8906f35: P2 M Formalism Main Notions Twisted Places rb l A le f6e1c8906f35
-- statement:
--   The P2 M Formalism Main Notions Twisted Places rb l A le f6e1c8906f35 construction uses the P2 M Formalism Main Notions Twisted Places rb l A le f6e1c8906f35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L390-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L390-L406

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35 (P : ParameterChoice' D L) :
    (D.R.r : ℝ) * L.sc.b' * lA L * Real.log L.sc.x ≤ D.R.m * L.sc.b := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«rb'lA_le» := P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
