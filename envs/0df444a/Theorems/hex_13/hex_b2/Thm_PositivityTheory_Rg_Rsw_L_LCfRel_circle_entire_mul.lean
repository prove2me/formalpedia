-- Prove2me | Theorems.hex_13.hex_b2.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_circle_entire_mul
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.circle_entire_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:17.62333+00:00
-- url     : https://prove2.me/theorems/13b24eca-63ba-4b9c-98e2-9d450519d63c
-- title:
--   LCf Rel: circle entire mul
-- statement:
--   The LCf Rel construction uses the circle entire mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelB.lean#L10-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelB.lean#L10-L58

import Mathlib
import Definitions.hex_ee.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel

theorem PositivityTheory.Rg.Rsw.L.LCfRel.circle_entire_mul (c : ℂ → ℂ) (hc : Differentiable ℂ c) (f : ℂ → ℂ) (s₀ : ℂ) {ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f (sphere s₀ ε)) (k : ℕ) (hk : 1 ≤ k)
    (h0 : ∀ j, k < j → (∮ z in C(s₀, ε), (z - s₀) ^ (j - 1) * f z) = 0) :
    (∮ z in C(s₀, ε), (z - s₀) ^ (k - 1) * (c z * f z)) = c s₀ * ∮ z in C(s₀, ε), (z - s₀) ^ (k - 1) * f z := by sorry
