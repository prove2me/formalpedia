-- Prove2me | Theorems.hex_36.hex_87.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_addOf
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.const_addOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:10:10.309054+00:00
-- url     : https://prove2.me/theorems/36871c61-2fb0-5bd9-a41b-a4bbde4fd52e
-- title:
--   Partial Deriv Eval: const add Of
-- statement:
--   The Partial Deriv Eval construction uses the const add Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L267-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L267-L269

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

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.const_addOf (Y : FBChart C V O dd) {n : ℕ} (k k' : Fin n) (j : Fin dd) :
    constantCoeff (addOf Y.B.G.F (pt C dd k) (pt C dd k') j) = 0 := by sorry
