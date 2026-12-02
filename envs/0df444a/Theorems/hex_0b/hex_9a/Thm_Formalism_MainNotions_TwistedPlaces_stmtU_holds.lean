-- Prove2me | Theorems.hex_0b.hex_9a.Thm_Formalism_MainNotions_TwistedPlaces_stmtU_holds
-- name    : Formalism.MainNotions.TwistedPlaces.stmtU_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:27.338139+00:00
-- url     : https://prove2.me/theorems/0b9a45c3-e4a4-5610-85cd-14629a9a0da0
-- title:
--   Twisted Places: stmt U holds
-- statement:
--   The Twisted Places construction uses the stmt U holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1141-L1158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1141-L1158

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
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
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.TwistedPlaces.stmtU_holds (eps : ℝ) : UniformExportStatement eps := by sorry
