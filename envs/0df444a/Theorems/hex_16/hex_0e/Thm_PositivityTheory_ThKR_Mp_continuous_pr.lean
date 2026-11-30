-- Prove2me | Theorems.hex_16.hex_0e.Thm_PositivityTheory_ThKR_Mp_continuous_pr
-- name    : PositivityTheory.ThKR.Mp.continuous_pr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:22:35.29127+00:00
-- url     : https://prove2.me/theorems/160e6a15-45f1-595a-870f-5e36541514c4
-- title:
--   Mp: continuous pr
-- statement:
--   The Mp construction uses the continuous pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/ContinuousPair.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/ContinuousPair.lean#L112-L114

import Definitions.hex_04.hex_82.Def_Development_WeilBound_ThetaLifts_Reductions_LocalLift
import Definitions.hex_39.hex_8f.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_ContinuousPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology PositivityTheory.ThKR.LL
open scoped Real ContDiff
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Mp
variable (l : Type) [Fintype l] [DecidableEq l]
variable {l}

theorem PositivityTheory.ThKR.Mp.continuous_pr : Continuous (pr : G l → Sp l) := by sorry
