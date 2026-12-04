-- Prove2me | Theorems.hex_48.hex_5e.Thm_PositivityTheory_ThKR_norm_le_lin
-- name    : PositivityTheory.ThKR.norm_le_lin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:36.327369+00:00
-- url     : https://prove2.me/theorems/485eac21-283f-5eef-aa36-1a1c5827cabe
-- title:
--   Th KR: norm le lin
-- statement:
--   The Th KR construction uses the norm le lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L70-L74

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up

theorem PositivityTheory.ThKR.norm_le_lin {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : ℝ → B} {g' : B} (h : HasDerivAt g g' 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ‖g t - g 0‖ ≤ C * |t| := by sorry
