-- Prove2me | Theorems.hex_07.hex_55.Thm_Formalism_L2_FormalSeriesBounds_OAct_oActTySt_holds
-- name    : Formalism.L2.FormalSeriesBounds.OAct.oActTySt_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:52:23.516242+00:00
-- url     : https://prove2.me/theorems/0755d1ba-009f-5032-bd6d-799db85edcbd
-- title:
--   OAct: o Act Ty St holds
-- statement:
--   The OAct construction uses the o Act Ty St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOAct.lean#L60-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOAct.lean#L60-L167

import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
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
open Formalism.L2.FormalSeriesBounds.OAct
open PartialDerivEval LogEx OActLog OActSg
variable {C : Type} [Field C]
variable {dd : ℕ}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.OAct.oActTySt_holds : OActTySt := by sorry
