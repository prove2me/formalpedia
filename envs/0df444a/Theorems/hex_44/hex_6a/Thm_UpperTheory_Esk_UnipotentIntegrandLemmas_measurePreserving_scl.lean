-- Prove2me | Theorems.hex_44.hex_6a.Thm_UpperTheory_Esk_UnipotentIntegrandLemmas_measurePreserving_scl
-- name    : UpperTheory.Esk.UnipotentIntegrandLemmas.measurePreserving_scl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:22.480211+00:00
-- url     : https://prove2.me/theorems/446a0d3e-6cbf-483e-8346-4b8041dca077
-- title:
--   Unipotent Integrand Lemmas: measure Preserving scl
-- statement:
--   The Unipotent Integrand Lemmas construction uses the measure Preserving scl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/SigmaFiniteInverseAbsDensity.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/SigmaFiniteInverseAbsDensity.lean#L62-L73

import Mathlib
import Definitions.hex_7c.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentIntegrandLemmas

theorem UpperTheory.Esk.UnipotentIntegrandLemmas.measurePreserving_scl (t : ℝ) (ht : t ≠ 0) : MeasurePreserving (scl t ht) nu1 nu1 := by sorry
