-- Prove2me | Theorems.hex_00.hex_21.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_mm_exists
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.mm_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:32:29.044254+00:00
-- url     : https://prove2.me/theorems/00211d9c-d51f-5346-8b8b-f9cbdcceb80c
-- title:
--   Row Tie PKey: mm exists
-- statement:
--   The Row Tie PKey construction uses the mm exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L15-L22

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

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.mm_exists {a : C} (h : V.MM a) : ∃ r : ℝ, 0 < r ∧ V.Ge r a := by sorry
