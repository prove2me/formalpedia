-- Prove2me | Theorems.hex_45.hex_f8.Thm_Formalism_BasicNotions_m_pow_four_le_n
-- name    : Formalism.BasicNotions.m_pow_four_le_n
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:28:51.830048+00:00
-- url     : https://prove2.me/theorems/45f8d9b0-4bc2-4147-b698-bfd30a7c02d2
-- title:
--   Basic Notions: m pow four le n
-- statement:
--   The Basic Notions construction uses the m pow four le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/FourthPowerRankLeNF.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/FourthPowerRankLeNF.lean#L8-L53

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.MainNotions

theorem Formalism.BasicNotions.m_pow_four_le_n {D : D7} (L : SizeData₂ D) (hN : SizeN L) (hM : SizeM L) : D.R.m ^ 4 ≤ D.R.n := by sorry
