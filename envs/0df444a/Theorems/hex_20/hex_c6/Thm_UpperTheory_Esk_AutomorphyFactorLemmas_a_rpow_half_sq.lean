-- Prove2me | Theorems.hex_20.hex_c6.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_a_rpow_half_sq
-- name    : UpperTheory.Esk.AutomorphyFactorLemmas.a_rpow_half_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:31.192112+00:00
-- url     : https://prove2.me/theorems/20c635cd-18c3-56ec-8e86-4c3e51759bfe
-- title:
--   Automorphy Factor Lemmas: a rpow half sq
-- statement:
--   The Automorphy Factor Lemmas construction uses the a rpow half sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ARpowHalfSq.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ARpowHalfSq.lean#L17-L18

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_33.hex_7e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ARpowHalfSq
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.AutomorphyFactorLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.AutomorphyFactorLemmas.a_rpow_half_sq {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : a ^ ((k : ℝ) / 2) * a ^ ((k : ℝ) / 2) = a ^ k := by sorry
