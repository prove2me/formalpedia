-- Prove2me | Theorems.hex_1c.hex_da.Thm_Formalism_MainNotions_flipTwoThree_familySlopeLowerOpen_of_std
-- name    : Formalism.MainNotions.flipTwoThree.familySlopeLowerOpen_of_std
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:06:50.397544+00:00
-- url     : https://prove2.me/theorems/1cdae6f9-b16b-48bb-a394-9cbca9b6f578
-- title:
--   flip Two Three: family Slope Lower Open of std
-- statement:
--   The flip Two Three construction uses the family Slope Lower Open of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L194-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L194-L197

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.familySlopeLowerOpen_of_std (hS : StdSlopeLow) (hH : HookBound) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (h : fam0 Fm ColSlopeEq) : FamilySlopeLowerOpenPart Fm := by sorry
