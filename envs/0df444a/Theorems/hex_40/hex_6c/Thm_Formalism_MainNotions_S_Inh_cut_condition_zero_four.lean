-- Prove2me | Theorems.hex_40.hex_6c.Thm_Formalism_MainNotions_S_Inh_cut_condition_zero_four
-- name    : Formalism.MainNotions.S.Inh.cut_condition_zero_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:21:43.007075+00:00
-- url     : https://prove2.me/theorems/406c040c-f0f8-59bb-ab76-cff0bde8371a
-- title:
--   Inh: cut condition zero four
-- statement:
--   The Inh construction uses the cut condition zero four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L401-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L401-L406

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

theorem Formalism.MainNotions.S.Inh.cut_condition_zero_four : Formalism.MainNotions.S.IsCutS (fun _ : Fin (0 + 1) => ((0 : ℕ) : ℝ)) (fun _ => ((4 : ℕ) : ℝ)) (Set.Icc (-2) (-2)) := by sorry
