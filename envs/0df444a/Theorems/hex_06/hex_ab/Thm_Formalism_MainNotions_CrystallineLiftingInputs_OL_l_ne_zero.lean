-- Prove2me | Theorems.hex_06.hex_ab.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_ne_zero
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.OL.l_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:21:49.396377+00:00
-- url     : https://prove2.me/theorems/06abd577-a58b-5542-96f6-a4b07f6e2d6b
-- title:
--   OL: l ne zero
-- statement:
--   The OL construction uses the l ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L20-L24

import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.OL
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.CrystallineLiftingInputs.OL.l_ne_zero (LL : FinExt l) : ((l : ℕ) : ↥(OL LL)) ≠ 0 := by sorry
