-- Prove2me | Theorems.hex_0e.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_splitting_of_lift_and_shape
-- name    : Formalism.MainNotions.UnusedSlot80.splitting_of_lift_and_shape
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:55.975226+00:00
-- url     : https://prove2.me/theorems/0e0c381f-2e94-5248-a116-396595a81d3c
-- title:
--   Unused Slot80: splitting of lift and shape
-- statement:
--   The Unused Slot80 construction uses the splitting of lift and shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L302-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L302-L308

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.splitting_of_lift_and_shape (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hL : Split.SplitLiftL D HW) (hS : Split.SplitShapeL D HW) :
    SplittingTheoremArcLifting D HW F Cm := by sorry
