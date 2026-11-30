-- Prove2me | Theorems.hex_24.hex_d8.Thm_UpperTheory_Esk_ActionsPreserveMeasuresLemmas_countable_PG
-- name    : UpperTheory.Esk.ActionsPreserveMeasuresLemmas.countable_PG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:31.834618+00:00
-- url     : https://prove2.me/theorems/24d891b2-dd27-4785-a362-97367243d3ce
-- title:
--   Actions Preserve Measures Lemmas: countable PG
-- statement:
--   The Actions Preserve Measures Lemmas construction uses the countable PG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionsPreserveMeasuresProof.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionsPreserveMeasuresProof.lean#L21-L25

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

theorem UpperTheory.Esk.ActionsPreserveMeasuresLemmas.countable_PG (F : Type) [Field F] [Countable F] : Countable (PG F) := by sorry
