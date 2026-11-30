-- Prove2me | Theorems.hex_29.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_first
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.eval_first_two_points_first
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:02:43.948104+00:00
-- url     : https://prove2.me/theorems/29b422b4-5b2d-4444-9eee-717d854a2ea3
-- title:
--   Partial Deriv Eval: eval first two points first
-- statement:
--   The Partial Deriv Eval construction uses the eval first two points first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L196-L198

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

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.eval_first_two_points_first (j : Fin dd) :
    ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (pt C dd 0 j) = pt C dd 0 j := by sorry
