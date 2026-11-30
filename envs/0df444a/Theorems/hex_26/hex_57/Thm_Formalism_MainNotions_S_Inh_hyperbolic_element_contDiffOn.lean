-- Prove2me | Theorems.hex_26.hex_57.Thm_Formalism_MainNotions_S_Inh_hyperbolic_element_contDiffOn
-- name    : Formalism.MainNotions.S.Inh.hyperbolic_element_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:53.453475+00:00
-- url     : https://prove2.me/theorems/265725b8-9dff-591b-a073-34cf85bdc72d
-- title:
--   Inh: hyperbolic element cont Diff On
-- statement:
--   The Inh construction uses the hyperbolic element cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L195-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L195-L202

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

theorem Formalism.MainNotions.S.Inh.hyperbolic_element_contDiffOn (i j : Fin 2) : ContDiffOn ℝ ∞ (fun ζ : ℂ => hyperbolicU11Element ζ i j) {ζ : ℂ | 1 < Complex.normSq ζ} := by sorry
