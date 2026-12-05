-- Prove2me | Theorems.hex_21.hex_cb.Thm_GlobalTheory_T_holomorphic_isBigO_of_half_power_bound
-- name    : GlobalTheory.T.holomorphic_isBigO_of_half_power_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:34:17.809094+00:00
-- url     : https://prove2.me/theorems/21cbd6e8-ca5d-5214-a738-806b8f64b1b4
-- title:
--   T: holomorphic is Big O of half power bound
-- statement:
--   The T construction uses the holomorphic is Big O of half power bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/HolomorphicIsBigOOfHalfPowerBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/HolomorphicIsBigOOfHalfPowerBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_59.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBound
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBoundStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphic_isBigO_of_half_power_bound : ∀ (n a : ℕ) (g : V n → ℂ) (ρ C : ℝ), 0 < n → 0 < ρ → DifferentiableOn ℂ g (Metric.ball 0 ρ) → (∀ z : V n, z ≠ 0 → ‖z‖ < ρ → ‖g z‖ ≤ C * ‖z‖ ^ ((a : ℝ) - 1 / 2)) → g =O[𝓝 0] fun z => ‖z‖ ^ a := by sorry
