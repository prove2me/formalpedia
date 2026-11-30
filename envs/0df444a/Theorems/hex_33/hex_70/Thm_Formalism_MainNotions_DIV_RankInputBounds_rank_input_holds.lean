-- Prove2me | Theorems.hex_33.hex_70.Thm_Formalism_MainNotions_DIV_RankInputBounds_rank_input_holds
-- name    : Formalism.MainNotions.DIV.RankInputBounds.rank_input_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:12.564884+00:00
-- url     : https://prove2.me/theorems/3370bea9-5013-52b9-9089-28ca65173d20
-- title:
--   Rank Input Bounds: rank input holds
-- statement:
--   The Rank Input Bounds construction uses the rank input holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputBounds.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputBounds.lean#L16-L18

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.RankInputBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts

theorem Formalism.MainNotions.DIV.RankInputBounds.rank_input_holds (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (CRd : ℝ) (hC : 6 ≤ CRd) :
    ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd := by sorry
