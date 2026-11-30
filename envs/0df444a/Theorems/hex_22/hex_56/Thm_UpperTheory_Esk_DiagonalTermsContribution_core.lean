-- Prove2me | Theorems.hex_22.hex_56.Thm_UpperTheory_Esk_DiagonalTermsContribution_core
-- name    : UpperTheory.Esk.DiagonalTermsContribution.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:17.019421+00:00
-- url     : https://prove2.me/theorems/2256d77b-515b-4d09-b054-09d6a303b5f0
-- title:
--   Diagonal Terms Contribution: core
-- statement:
--   The Diagonal Terms Contribution construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L117-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L117-L175

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk

theorem UpperTheory.Esk.DiagonalTermsContribution.core {I : Type} [Fintype I] [DecidableEq I] [SigmaFinite (volume : Measure P)] (v : I)
    {ν : Measure {y : ℝ // y ≠ 0}} [SFinite ν]
    (E : ℝ × {y : ℝ // y ≠ 0} ≃ᵐ P) (hE : MeasurePreserving E ((volume : Measure ℝ).prod ν) volume)
    (φ : ℝ → ℂ) (hφ : ∫ x, φ x = 0) (fac : I → P → ℂ) (hfac : ∀ x y, fac v (E (x, y)) = φ x)
    (c : ℂ) (b : X I → ℝ)
    (hb : ∀ (z : X I) x y, b (Function.update z v (E (x, y))) = b (Function.update z v (E (0, y))))
    (hint : Integrable (fun z : X I => b z • (c * ∏ i, fac i (z i)))) :
    ∫ z : X I, b z • (c * ∏ i, fac i (z i)) = 0 := by sorry
