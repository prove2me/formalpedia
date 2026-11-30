-- Prove2me | Theorems.hex_23.hex_64.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:45.504808+00:00
-- url     : https://prove2.me/theorems/2364fce5-9b29-5097-a42e-eb0122466a72
-- title:
--   P2 M Formalism Main Notions Twisted Places b  ge one 44977f2312f4: P2 M Formalism Main Notions Twisted Places b  ge one 44977f2312f4
-- statement:
--   The P2 M Formalism Main Notions Twisted Places b  ge one 44977f2312f4 construction uses the P2 M Formalism Main Notions Twisted Places b  ge one 44977f2312f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L98-L110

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4 : 1 ≤ L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«b'_ge_one» := P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4
