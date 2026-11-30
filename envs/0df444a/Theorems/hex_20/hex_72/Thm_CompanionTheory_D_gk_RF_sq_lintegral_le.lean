-- Prove2me | Theorems.hex_20.hex_72.Thm_CompanionTheory_D_gk_RF_sq_lintegral_le
-- name    : CompanionTheory.D.gk.RF.sq_lintegral_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:32:28.438898+00:00
-- url     : https://prove2.me/theorems/20725bac-a7dc-5792-8601-c7a92e3efa22
-- title:
--   RF: sq lintegral le
-- statement:
--   The RF construction uses the sq lintegral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/FiniteDimensionalFromLinearForms.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/FiniteDimensionalFromLinearForms.lean#L11-L22

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF

theorem CompanionTheory.D.gk.RF.sq_lintegral_le {X : Type} [MeasurableSpace X] (μ : Measure X) {θ f : X → ℝ≥0∞} (hθ : AEMeasurable θ μ)
    (hf : AEMeasurable f μ) : (∫⁻ y, θ y * f y ∂μ) ^ 2 ≤ (∫⁻ y, θ y ∂μ) * ∫⁻ y, θ y * f y ^ 2 ∂μ := by sorry
