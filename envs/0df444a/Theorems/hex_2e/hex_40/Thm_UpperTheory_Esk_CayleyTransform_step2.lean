-- Prove2me | Theorems.hex_2e.hex_40.Thm_UpperTheory_Esk_CayleyTransform_step2
-- name    : UpperTheory.Esk.CayleyTransform.step2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:24.77415+00:00
-- url     : https://prove2.me/theorems/2e40a1a0-6d53-4060-a36c-a7d111a45c26
-- title:
--   Cayley Transform: step2
-- statement:
--   The Cayley Transform construction uses the step2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L73-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L73-L99

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_ee.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CayleyTransformProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Complex Metric
open scoped ComplexConjugate Real
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CayleyTransform

theorem UpperTheory.Esk.CayleyTransform.step2 (g : ℂ → ℂ) (hg : IntegrableOn g {t : ℂ | 0 < t.im}) :
    IntegrableOn (fun w => ((4 / normSq (1 - w) ^ 2 : ℝ) : ℂ) * g (cay w)) (ball 0 1) ∧
    ∫ t in {t : ℂ | 0 < t.im}, g t = ∫ w in ball (0 : ℂ) 1, ((4 / normSq (1 - w) ^ 2 : ℝ) : ℂ) * g (cay w) := by sorry
