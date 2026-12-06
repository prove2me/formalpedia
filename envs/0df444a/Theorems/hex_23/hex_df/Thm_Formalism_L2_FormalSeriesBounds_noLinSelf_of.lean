-- Prove2me | Theorems.hex_23.hex_df.Thm_Formalism_L2_FormalSeriesBounds_noLinSelf_of
-- name    : Formalism.L2.FormalSeriesBounds.noLinSelf_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:39:02.499138+00:00
-- url     : https://prove2.me/theorems/23df2d9e-dc64-50d8-be65-787c82fdfb14
-- title:
--   Formal Series Bounds: no Lin Self of
-- statement:
--   The Formal Series Bounds construction uses the no Lin Self of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfOfProjection.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfOfProjection.lean#L9-L10

import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.noLinSelf_of (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) : NoLinSelfSt := by sorry
