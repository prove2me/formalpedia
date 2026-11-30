-- Prove2me | Theorems.hex_06.hex_b4.Thm_Formalism_MainNotions_DIV_CutRk_rank_input_of_dual_bound
-- name    : Formalism.MainNotions.DIV.CutRk.rank_input_of_dual_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:27:43.567508+00:00
-- url     : https://prove2.me/theorems/06b4cab0-6f0d-4b87-b383-d2c111a21690
-- title:
--   Cut Rk: rank input of dual bound
-- statement:
--   The Cut Rk construction uses the rank input of dual bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputOfDualBound.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputOfDualBound.lean#L54-L56

import Mathlib
import Definitions.hex_fc.hex_ae.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutRk
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.CutRk.rank_input_of_dual_bound (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (hT : ConditionalKappaBounds.Rk.DPle D X) (CRd : ℝ) (hC : 6 ≤ CRd) : ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd := by sorry
