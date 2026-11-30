-- Prove2me | Theorems.hex_31.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_projFB_of_lie
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePProj.projFB_of_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:08.185253+00:00
-- url     : https://prove2.me/theorems/318a3a95-c88a-588f-8677-c867a717d15b
-- title:
--   Row Tie PProj: proj FB of lie
-- statement:
--   The Row Tie PProj construction uses the proj FB of lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFBTop.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFBTop.lean#L7-L7

import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePProj

theorem Formalism.L2.FormalSeriesBounds.RowTiePProj.projFB_of_lie (hLie : ProjLieSt) : ProjFBSt := by sorry
