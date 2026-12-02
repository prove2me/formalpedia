-- Prove2me | Theorems.hex_1d.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_OActSg_pderiv_second_eval_first
-- name    : Formalism.L2.FormalSeriesBounds.OActSg.pderiv_second_eval_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:14:35.336269+00:00
-- url     : https://prove2.me/theorems/1dfe6af7-0b1d-5efe-8550-5150028ef39f
-- title:
--   OAct Sg: pderiv second eval first
-- statement:
--   The OAct Sg construction uses the pderiv second eval first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSg.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSg.lean#L20-L21

import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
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
open Formalism.L2.FormalSeriesBounds.OActSg
open PartialDerivEval LogEx OActLog
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.OActSg.pderiv_second_eval_first (f : PS C 1 dd) (i : Fin dd) : pderiv C ((1 : Fin 2), i) (ev (n := 2) ![pt C dd 0] f) = 0 := by sorry
