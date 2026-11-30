-- Prove2me | Theorems.hex_2a.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_group_law_right_zero
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.group_law_right_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:58.354741+00:00
-- url     : https://prove2.me/theorems/2aabbc84-d755-5be5-84d8-bfdc96b6c6bf
-- title:
--   Partial Deriv Eval: group law right zero
-- statement:
--   The Partial Deriv Eval construction uses the group law right zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L271-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L271-L293

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.group_law_right_zero (Y : FBChart C V O dd) (j : Fin dd) :
    ev (n := 2) (![pt C dd 1, 0] : Fin 2 → Pt C 2 dd) (Y.B.G.F j) = pt C dd 1 j := by sorry
