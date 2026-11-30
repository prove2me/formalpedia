-- Prove2me | Theorems.hex_33.hex_a4.Thm_Formalism_MainNotions_S_Inh_sqrt_normSq_sub_one_contDiffOn
-- name    : Formalism.MainNotions.S.Inh.sqrt_normSq_sub_one_contDiffOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:47:43.873928+00:00
-- url     : https://prove2.me/theorems/33a4fe18-edc2-4657-8554-814d318109b2
-- title:
--   Inh: sqrt norm Sq sub one cont Diff On
-- statement:
--   The Inh construction uses the sqrt norm Sq sub one cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L187-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L187-L193

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.S.Inh.sqrt_normSq_sub_one_contDiffOn :
    ContDiffOn ℝ ∞ (fun ζ : ℂ => ((Real.sqrt (Complex.normSq ζ - 1) : ℝ) : ℂ)) {ζ : ℂ | 1 < Complex.normSq ζ} := by sorry
