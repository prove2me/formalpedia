-- Prove2me | Theorems.hex_0f.hex_d5.Thm_GlobalTheory_IntegralToOrder_sum_sq_upper
-- name    : GlobalTheory.IntegralToOrder.sum_sq_upper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:54:52.321995+00:00
-- url     : https://prove2.me/theorems/0fd570a8-3d2c-5508-bfc1-6fae3029e149
-- title:
--   Integral To Order: sum sq upper
-- statement:
--   The Integral To Order construction uses the sum sq upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/LintegralNormLtTop.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/LintegralNormLtTop.lean#L17-L31

import Mathlib
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicBoundOfWeightedL2Statement
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBoundStatement
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralNormLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.IntegralToOrder
open Filter Metric

theorem GlobalTheory.IntegralToOrder.sum_sq_upper {n m : ℕ} {s : Fin m → V n → ℂ} (hs : ∀ k, DifferentiableAt ℂ (s k) 0)
    (hs0 : ∀ k, s k 0 = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 (0 : V n), ∑ k, ‖s k z‖ ^ 2 ≤ B * ‖z‖ ^ 2 := by sorry
