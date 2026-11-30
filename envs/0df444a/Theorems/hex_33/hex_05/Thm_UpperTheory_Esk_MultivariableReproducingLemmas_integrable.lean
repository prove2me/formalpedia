-- Prove2me | Theorems.hex_33.hex_05.Thm_UpperTheory_Esk_MultivariableReproducingLemmas_integrable
-- name    : UpperTheory.Esk.MultivariableReproducingLemmas.integrable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:20.408382+00:00
-- url     : https://prove2.me/theorems/3305e285-a666-4970-9b8f-c130900d2333
-- title:
--   Multivariable Reproducing Lemmas: integrable
-- statement:
--   The Multivariable Reproducing Lemmas construction uses the integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormulaProof.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormulaProof.lean#L32-L56

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7d.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormulaProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MultivariableReproducingLemmas

theorem UpperTheory.Esk.MultivariableReproducingLemmas.integrable {I : Type} [Fintype I] (hb : B1b) (hK : KapInt) (k : I → ℕ)
    (hk : ∀ v, 4 ≤ k v) (f : X I → ℂ) (hf : Continuous f) (C : ℝ) (hC : ∀ z, ‖f z‖ * nrm k z ≤ C)
    (z : X I) : Integrable (fun w => qq k z w * f w) := by sorry
