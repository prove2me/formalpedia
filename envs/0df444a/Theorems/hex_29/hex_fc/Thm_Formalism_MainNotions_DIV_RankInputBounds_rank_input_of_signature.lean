-- Prove2me | Theorems.hex_29.hex_fc.Thm_Formalism_MainNotions_DIV_RankInputBounds_rank_input_of_signature
-- name    : Formalism.MainNotions.DIV.RankInputBounds.rank_input_of_signature
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:13.045266+00:00
-- url     : https://prove2.me/theorems/29fc284b-a6dc-57e5-8117-ed1692e6c8f4
-- title:
--   Rank Input Bounds: rank input of signature
-- statement:
--   The Rank Input Bounds construction uses the rank input of signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputBounds.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputBounds.lean#L12-L14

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

theorem Formalism.MainNotions.DIV.RankInputBounds.rank_input_of_signature (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (h : ∀ d, min (X.P6.jj d) (X.P6.rk d - X.P6.jj d) ≤ D.R.m) (CRd : ℝ) (hC : 6 ≤ CRd) : ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd := by sorry
