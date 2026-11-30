-- Prove2me | Theorems.hex_2a.hex_08.Thm_ReciprocityTheory_L2DbarEstimates_F_continuous_of_smoothR
-- name    : ReciprocityTheory.L2DbarEstimates.F.continuous_of_smoothR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:17:23.778667+00:00
-- url     : https://prove2.me/theorems/2a085f75-9d04-5a2d-b913-f6278e3380bb
-- title:
--   F: continuous of smooth R
-- statement:
--   The F construction uses the continuous of smooth R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L10-L22

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.continuous_of_smoothR (n : ℕ) {M : Type*} [TopologicalSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (ψ : M → ℝ) (hψ : SmoothR n z ψ) : Continuous ψ := by sorry
