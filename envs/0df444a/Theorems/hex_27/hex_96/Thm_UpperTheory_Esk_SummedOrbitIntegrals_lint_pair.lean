-- Prove2me | Theorems.hex_27.hex_96.Thm_UpperTheory_Esk_SummedOrbitIntegrals_lint_pair
-- name    : UpperTheory.Esk.SummedOrbitIntegrals.lint_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:16:00.55718+00:00
-- url     : https://prove2.me/theorems/27966ada-d3d4-5ed6-8bce-269229bd394c
-- title:
--   Summed Orbit Integrals: lint pair
-- statement:
--   The Summed Orbit Integrals construction uses the lint pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFsum.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFsum.lean#L21-L23

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7b.hex_ce.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.SummedOrbitIntegrals
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]

theorem UpperTheory.Esk.SummedOrbitIntegrals.lint_pair (μ : Measure β) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f q ∂(Measure.count.prod μ) = ∑' a, ∫⁻ y, f (a, y) ∂μ := by sorry
