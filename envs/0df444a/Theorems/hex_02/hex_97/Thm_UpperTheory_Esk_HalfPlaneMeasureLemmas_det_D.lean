-- Prove2me | Theorems.hex_02.hex_97.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_det_D
-- name    : UpperTheory.Esk.HalfPlaneMeasureLemmas.det_D
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:23.358049+00:00
-- url     : https://prove2.me/theorems/0297fd54-635e-470f-afac-48ae1247c97c
-- title:
--   Half Plane Measure Lemmas: det D
-- statement:
--   The Half Plane Measure Lemmas construction uses the det D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean#L47-L49

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.HalfPlaneMeasureLemmas.det_D (g : GL (Fin 2) ℝ) (z : ℂ) :
    (D g z).det = Complex.normSq ((g.val.det : ℂ) / den g z ^ 2) := by sorry
