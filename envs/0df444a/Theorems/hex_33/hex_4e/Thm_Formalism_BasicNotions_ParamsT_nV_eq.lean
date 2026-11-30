-- Prove2me | Theorems.hex_33.hex_4e.Thm_Formalism_BasicNotions_ParamsT_nV_eq
-- name    : Formalism.BasicNotions.ParamsT.nV_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:24:17.173525+00:00
-- url     : https://prove2.me/theorems/334e556e-201c-48d5-a987-1c26480ab4dd
-- title:
--   Params T: n V eq
-- statement:
--   The Params T construction uses the n V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L26-L31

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

theorem Formalism.BasicNotions.ParamsT.nV_eq {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    D.R.nV = T.TO * T.nWn + (8 * D.R.f * D.R.r + 4) := by sorry
