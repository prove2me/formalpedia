-- Prove2me | Theorems.hex_21.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_lintegral_ball_translate
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_lintegral_ball_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:31.981648+00:00
-- url     : https://prove2.me/theorems/21ef3bd4-7939-5faa-a751-8aab8c7525c8
-- title:
--   I: fx lintegral ball translate
-- statement:
--   The I construction uses the fx lintegral ball translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedB.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedB.lean#L10-L17

import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.I.fx_lintegral_ball_translate {n : ℕ} (y₀ : V n) (ρ : ℝ) (Φ : V n → ℝ≥0∞) :
    ∫⁻ y in ball (0 : V n) ρ, Φ (y₀ + y) = ∫⁻ y in ball y₀ ρ, Φ y := by sorry
