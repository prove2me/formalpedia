-- Prove2me | Theorems.hex_47.hex_a6.Thm_LevelStatements_Lv_psCoprime
-- name    : LevelStatements.Lv.psCoprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:13.453338+00:00
-- url     : https://prove2.me/theorems/47a6ff4d-5228-546e-b89a-cbf7e2df559b
-- title:
--   Lv: ps Coprime
-- statement:
--   The Lv construction uses the ps Coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCoprimeDvdSub.lean#L78-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCoprimeDvdSub.lean#L78-L93

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing

theorem LevelStatements.Lv.psCoprime : PsCoprimeStatement := by sorry
