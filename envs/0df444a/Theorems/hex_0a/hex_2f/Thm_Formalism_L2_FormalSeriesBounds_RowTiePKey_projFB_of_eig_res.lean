-- Prove2me | Theorems.hex_0a.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_projFB_of_eig_res
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.projFB_of_eig_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:46:55.986679+00:00
-- url     : https://prove2.me/theorems/0a2f8d49-e456-51e4-a2ef-da3ba88ae260
-- title:
--   Row Tie PKey: proj FB of eig res
-- statement:
--   The Row Tie PKey construction uses the proj FB of eig res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTop.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTop.lean#L9-L10

import Definitions.hex_9f.hex_61.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
import Definitions.hex_cd.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePSplitLA
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.projFB_of_eig_res (hE : KeyEigSt) (hR : KeyResSt) : ProjFBSt := by sorry
