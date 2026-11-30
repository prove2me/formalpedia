-- Prove2me | Theorems.hex_32.hex_1a.Thm_CompanionTheory_RgExh_Dec_L_SA_lint_smul_lt
-- name    : CompanionTheory.RgExh.Dec.L.SA.lint_smul_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:02:38.879843+00:00
-- url     : https://prove2.me/theorems/321a5a30-a365-5522-8b13-0057bc140435
-- title:
--   SA: lint smul lt
-- statement:
--   The SA construction uses the lint smul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L105-L111

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgExh.Dec.L.SA.lint_smul_lt {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℂ) (f : α → ℂ) (w : α → ℝ≥0∞)
    (hF : ∫⁻ a, ‖f a‖ₑ ^ 2 * w a ∂μ < ⊤) : ∫⁻ a, ‖c * f a‖ₑ ^ 2 * w a ∂μ < ⊤ := by sorry
