-- Prove2me | Theorems.hex_19.hex_be.Thm_GlobalTheory_IntegralToOrder_lintegral_norm_lt_top
-- name    : GlobalTheory.IntegralToOrder.lintegral_norm_lt_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:54:55.74213+00:00
-- url     : https://prove2.me/theorems/19bea3ec-9b31-5953-b9d3-d14ee7cdc197
-- title:
--   Integral To Order: lintegral norm lt top
-- statement:
--   The Integral To Order construction uses the lintegral norm lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/LintegralNormLtTop.lean#L33-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/LintegralNormLtTop.lean#L33-L69

import Mathlib
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicBoundOfWeightedL2Statement
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBoundStatement
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralNormLtTop
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.IntegralToOrder.lintegral_norm_lt_top {n : ℕ} (hn : 0 < n) {g : V n → ℂ} {S : V n → ℝ} {c B e ρ δ : ℝ}
    (hc : 0 < c) (hB : 0 < B) (he : 0 ≤ e) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hlo : ∀ᶠ z in 𝓝 (0 : V n), c * ‖z‖ ^ 2 ≤ S z)
    (hup : ∀ᶠ z in 𝓝 (0 : V n), S z ≤ B * ‖z‖ ^ 2)
    (hint : ∫⁻ z in ball (0 : V n) ρ, ENNReal.ofReal (‖g z‖ ^ 2 * S z ^ (-e)) < ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∫⁻ z in ball (0 : V n) ε, ENNReal.ofReal (‖g z‖ ^ 2 * (‖z‖ ^ 2) ^ (-e)) < ⊤ := by sorry
