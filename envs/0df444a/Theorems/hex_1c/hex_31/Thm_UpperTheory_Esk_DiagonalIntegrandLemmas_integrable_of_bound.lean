-- Prove2me | Theorems.hex_1c.hex_31.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_integrable_of_bound
-- name    : UpperTheory.Esk.DiagonalIntegrandLemmas.integrable_of_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:07.689908+00:00
-- url     : https://prove2.me/theorems/1c3107c7-0b1b-4bf6-8daa-8dcfe4845865
-- title:
--   Diagonal Integrand Lemmas: integrable of bound
-- statement:
--   The Diagonal Integrand Lemmas construction uses the integrable of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean#L56-L61

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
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
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas

theorem UpperTheory.Esk.DiagonalIntegrandLemmas.integrable_of_bound {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ} (_hK : 0 ≤ K)
    (h : ∀ x, ‖f x‖ ≤ K / (1 + x ^ 2)) : Integrable f := by sorry
