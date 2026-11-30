-- Prove2me | Theorems.hex_0a.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_keyRes_holds
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.keyRes_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:39:31.772455+00:00
-- url     : https://prove2.me/theorems/0a9d5586-191e-5db8-a037-c19e4be93ebd
-- title:
--   Row Tie PKey Res: key Res holds
-- statement:
--   The Row Tie PKey Res construction uses the key Res holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean#L251-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean#L251-L264

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.keyRes_holds : KeyResSt := by sorry
