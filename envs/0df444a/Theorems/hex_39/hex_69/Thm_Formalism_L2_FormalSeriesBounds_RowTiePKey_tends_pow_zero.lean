-- Prove2me | Theorems.hex_39.hex_69.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_tends_pow_zero
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.tends_pow_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:46.019018+00:00
-- url     : https://prove2.me/theorems/396931c6-245e-56c3-a23f-77e567f74c86
-- title:
--   Row Tie PKey: tends pow zero
-- statement:
--   The Row Tie PKey construction uses the tends pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyGlue.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyGlue.lean#L17-L40

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_9f.hex_61.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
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
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.tends_pow_zero {a : C} (ha : V.MM a) : Tends V (fun n => a ^ V.l ^ n) 0 := by sorry
