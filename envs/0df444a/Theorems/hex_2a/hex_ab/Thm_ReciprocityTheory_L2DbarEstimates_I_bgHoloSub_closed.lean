-- Prove2me | Theorems.hex_2a.hex_ab.Thm_ReciprocityTheory_L2DbarEstimates_I_bgHoloSub_closed
-- name    : ReciprocityTheory.L2DbarEstimates.I.bgHoloSub_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:40.453381+00:00
-- url     : https://prove2.me/theorems/2aabab3a-5da9-52ad-a73e-e2559a03b015
-- title:
--   I: bg Holo Sub closed
-- statement:
--   The I construction uses the bg Holo Sub closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/Bergman.lean#L71-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/Bergman.lean#L71-L101

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_76.hex_66.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Bergman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff NNReal
noncomputable section
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]

theorem ReciprocityTheory.L2DbarEstimates.I.bgHoloSub_closed (n : ℕ) (X : EtaleStein n M) (ps : M → ℝ) (hps : SmoothR n X.z ps)
    (hpsm : Measurable ps) (hC : HoloClosedNeed n M) :
    IsClosed (bgHoloSub n X.z ps : Set (Lp ℂ 2 (bgMeas n X.z ps))) := by sorry
