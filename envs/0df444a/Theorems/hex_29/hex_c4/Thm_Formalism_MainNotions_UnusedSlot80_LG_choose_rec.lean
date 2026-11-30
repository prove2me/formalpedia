-- Prove2me | Theorems.hex_29.hex_c4.Thm_Formalism_MainNotions_UnusedSlot80_LG_choose_rec
-- name    : Formalism.MainNotions.UnusedSlot80.LG.choose_rec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:54:22.813733+00:00
-- url     : https://prove2.me/theorems/29c4076d-5810-5b00-a1ac-b6bcd0f156a3
-- title:
--   LG: choose rec
-- statement:
--   The LG construction uses the choose rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L149-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L149-L166

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]

theorem Formalism.MainNotions.UnusedSlot80.LG.choose_rec (r : R) (k : ℕ) :
    ((k : R) + 1) * Ring.choose r (k + 1) + (k : R) * Ring.choose r k = r * Ring.choose r k := by sorry
