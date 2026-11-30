-- Prove2me | Theorems.hex_0b.hex_d9.Thm_GlobalTheory_EX_nWv_lower
-- name    : GlobalTheory.EX.nWv_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:14:52.372801+00:00
-- url     : https://prove2.me/theorems/0bd9014f-cbc2-50b0-9709-65e26fb6b55f
-- title:
--   EX: n Wv lower
-- statement:
--   The EX construction uses the n Wv lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceWindowRankConditions.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceWindowRankConditions.lean#L9-L40

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_e9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.nWv_lower (R : Ranks) (s : Scale) :
    10 * R.r * (R.f + R.f * (R.k - 1) ^ 3) ≤ nWv R s := by sorry
