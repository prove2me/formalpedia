-- Prove2me | Theorems.hex_02.hex_7e.Thm_PositivityTheory_ThKF0_evaluation_at_zero_and_cone
-- name    : PositivityTheory.ThKF0.evaluation_at_zero_and_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:53:10.612066+00:00
-- url     : https://prove2.me/theorems/027ef898-356f-5d05-ba8d-4ec64b743fd7
-- title:
--   Th KF0: evaluation at zero and cone
-- statement:
--   The Th KF0 construction uses the evaluation at zero and cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaEvaluationZeroCone.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaEvaluationZeroCone.lean#L3-L3

import Definitions.hex_45.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvZero
import Definitions.hex_b9.hex_bb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaEvaluationZeroCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.ThKF0.evaluation_at_zero_and_cone : GlobalTheory.ThK.EvZero ∧ GlobalTheory.ThK.EvCone := by sorry
