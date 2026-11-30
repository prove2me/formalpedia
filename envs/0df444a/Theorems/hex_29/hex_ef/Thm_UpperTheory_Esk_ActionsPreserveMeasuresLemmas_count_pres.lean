-- Prove2me | Theorems.hex_29.hex_ef.Thm_UpperTheory_Esk_ActionsPreserveMeasuresLemmas_count_pres
-- name    : UpperTheory.Esk.ActionsPreserveMeasuresLemmas.count_pres
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:17.238297+00:00
-- url     : https://prove2.me/theorems/29ef077b-bc97-4a07-9e43-db12ef51384b
-- title:
--   Actions Preserve Measures Lemmas: count pres
-- statement:
--   The Actions Preserve Measures Lemmas construction uses the count pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionsPreserveMeasuresProof.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionsPreserveMeasuresProof.lean#L12-L19

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_c1.hex_3e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionsPreserveMeasuresProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ActionsPreserveMeasuresLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.ActionsPreserveMeasuresLemmas.count_pres {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] (f : α → α)
    (hf : Function.Bijective f) : MeasurePreserving f Measure.count Measure.count := by sorry
