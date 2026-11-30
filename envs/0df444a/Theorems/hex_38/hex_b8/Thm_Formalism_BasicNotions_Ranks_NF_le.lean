-- Prove2me | Theorems.hex_38.hex_b8.Thm_Formalism_BasicNotions_Ranks_NF_le
-- name    : Formalism.BasicNotions.Ranks.NF_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:16:44.965205+00:00
-- url     : https://prove2.me/theorems/38b836d5-e61c-5dad-ae6c-a83f667c4eaf
-- title:
--   Ranks: NF le
-- statement:
--   The Ranks construction uses the NF le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L7-L13

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.Ranks.NF_le (R : Ranks) : R.NF ≤ 2 * R.N R.m := by sorry
