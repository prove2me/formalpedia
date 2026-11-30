-- Prove2me | Theorems.hex_34.hex_02.Thm_Formalism_MainNotions_S_Inh_low_part_rank_one_eq
-- name    : Formalism.MainNotions.S.Inh.low_part_rank_one_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:40.172165+00:00
-- url     : https://prove2.me/theorems/3402267e-fef7-50e6-8f54-edb256f0beb6
-- title:
--   Inh: low part rank one eq
-- statement:
--   The Inh construction uses the low part rank one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L313-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L313-L316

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

theorem Formalism.MainNotions.S.Inh.low_part_rank_one_eq (x : ℝ) : lowK (Formalism.MainNotions.S.allPos 1) (fun _ => x) = fun _ => x := by sorry
