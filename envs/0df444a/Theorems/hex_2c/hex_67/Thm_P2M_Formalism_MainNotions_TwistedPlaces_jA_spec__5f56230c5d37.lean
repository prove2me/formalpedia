-- Prove2me | Theorems.hex_2c.hex_67.Thm_P2M_Formalism_MainNotions_TwistedPlaces_jA_spec__5f56230c5d37
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_jA_spec__5f56230c5d37
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:40:36.847433+00:00
-- url     : https://prove2.me/theorems/2c67dd9b-553e-5166-baa7-0116d773d06e
-- title:
--   P2 M Formalism Main Notions Twisted Places j A spec  5f56230c5d37: P2 M Formalism Main Notions Twisted Places j A spec  5f56230c5d37
-- statement:
--   The P2 M Formalism Main Notions Twisted Places j A spec  5f56230c5d37 construction uses the P2 M Formalism Main Notions Twisted Places j A spec  5f56230c5d37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L887-L896
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L887-L896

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_jA_spec__5f56230c5d37 (l : ℕ) (hl : 3 ≤ l) : lA L ≤ ((l : ℝ) - 1) ^ jA L l := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«jA_spec'» := P2M_Formalism_MainNotions_TwistedPlaces_jA_spec__5f56230c5d37
