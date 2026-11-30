-- Prove2me | Theorems.hex_08.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_mm_neg
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.mm_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:32:53.410867+00:00
-- url     : https://prove2.me/theorems/084be309-879b-58dc-99e9-e99fe2b3ad7b
-- title:
--   Row Tie PKey: mm neg
-- statement:
--   The Row Tie PKey construction uses the mm neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L33-L36

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.mm_neg {a : C} (ha : V.MM a) : V.MM (-a) := by sorry
