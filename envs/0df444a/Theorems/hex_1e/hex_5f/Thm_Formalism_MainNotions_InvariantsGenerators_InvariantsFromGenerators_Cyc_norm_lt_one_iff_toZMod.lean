-- Prove2me | Theorems.hex_1e.hex_5f.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_norm_lt_one_iff_toZMod
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.norm_lt_one_iff_toZMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:49.504736+00:00
-- url     : https://prove2.me/theorems/1e5fcbe2-e6e2-4507-a9e8-67cfaf6b5614
-- title:
--   Cyc: norm lt one iff to ZMod
-- statement:
--   The Cyc construction uses the norm lt one iff to ZMod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean#L9-L11

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
variable {l : ℕ} [hl : Fact l.Prime]

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.norm_lt_one_iff_toZMod (x : ℤ_[l]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by sorry
