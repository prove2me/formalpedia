-- Prove2me | Theorems.hex_02.hex_ed.Thm_UpperTheory_Esk_TruncationKernelLemmas_uX_nonneg
-- name    : UpperTheory.Esk.TruncationKernelLemmas.uX_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:08.649692+00:00
-- url     : https://prove2.me/theorems/02ed837a-6b63-4983-80f4-1bc634fcf94f
-- title:
--   Truncation Kernel Lemmas: u X nonneg
-- statement:
--   The Truncation Kernel Lemmas construction uses the u X nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean#L45-L46

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_3e.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfEcut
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.TruncationKernelLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.TruncationKernelLemmas.uX_nonneg {I : Type} [Fintype I] (hk0 : ∀ z w : P, 0 ≤ kap z w) (z : X I) : 0 ≤ uX z := by sorry
