-- Prove2me | Theorems.hex_0b.hex_2f.Thm_GlobalTheory_CuspCompact_exists_sum_exp_lt
-- name    : GlobalTheory.CuspCompact.exists_sum_exp_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:10:23.269266+00:00
-- url     : https://prove2.me/theorems/0b2fcbf7-7f7a-53df-a799-2c3358b3a8eb
-- title:
--   Cusp Compact: exists sum exp lt
-- statement:
--   The Cusp Compact construction uses the exists sum exp lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsCompactOfLeSumPnormSq.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsCompactOfLeSumPnormSq.lean#L14-L29

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
open GlobalTheory.CuspCompact

theorem GlobalTheory.CuspCompact.exists_sum_exp_lt {N : ℕ} (C c : Fin N → ℝ) (hc : ∀ k, 0 < c k) (c0 : ℝ) (h0 : 0 < c0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      ∑ k, C k * Real.exp (-2 * Real.pi * c k / s) < c0 := by sorry
