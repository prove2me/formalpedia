-- Prove2me | Theorems.hex_42.hex_b7.Thm_PositivityTheory_ThKR_tele
-- name    : PositivityTheory.ThKR.tele
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:47:31.064335+00:00
-- url     : https://prove2.me/theorems/42b777d8-42a9-59ce-8272-612913ea708d
-- title:
--   Th KR: tele
-- statement:
--   The Th KR construction uses the tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L18-L40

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
variable {𝕜 V B : Type} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

theorem PositivityTheory.ThKR.tele (j : V →ₗ[𝕜] B) (L : V →ₗ[𝕜] V) (μ : 𝕜) {q : ℝ} (hq : 1 ≤ q) (hL : ∀ v, ‖j (L v)‖ ≤ q * ‖j v‖)
    (hμ : ‖μ‖ ≤ q) (f : V) (n : ℕ) : ‖j (L^[n] f) - μ ^ n • j f‖ ≤ n * q ^ n * ‖j (L f) - μ • j f‖ := by sorry
