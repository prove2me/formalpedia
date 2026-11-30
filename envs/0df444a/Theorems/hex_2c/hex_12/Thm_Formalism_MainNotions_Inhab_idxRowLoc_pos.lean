-- Prove2me | Theorems.hex_2c.hex_12.Thm_Formalism_MainNotions_Inhab_idxRowLoc_pos
-- name    : Formalism.MainNotions.Inhab.idxRowLoc_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:07:25.92914+00:00
-- url     : https://prove2.me/theorems/2c12d806-9fed-5ff2-95d8-718df69655f4
-- title:
--   Inhab: idx Row Loc pos
-- statement:
--   The Inhab construction uses the idx Row Loc pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L121-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L121-L129

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.MainNotions.Inhab.idxRowLoc_pos (g k m : ℕ) [NeZero g] : 0 < idxRowLoc g k m := by sorry
