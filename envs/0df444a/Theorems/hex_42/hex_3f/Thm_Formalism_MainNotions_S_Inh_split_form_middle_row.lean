-- Prove2me | Theorems.hex_42.hex_3f.Thm_Formalism_MainNotions_S_Inh_split_form_middle_row
-- name    : Formalism.MainNotions.S.Inh.split_form_middle_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:06.322379+00:00
-- url     : https://prove2.me/theorems/423f01e9-fb98-4af8-9b81-ba756f7b621c
-- title:
--   Inh: split form middle row
-- statement:
--   The Inh construction uses the split form middle row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L936-L953
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L936-L953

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
variable (k r : ℕ)

theorem Formalism.MainNotions.S.Inh.split_form_middle_row (c : Fin (k + 1)) (m : Fin (2 * r + k + 1)) :
    Hpk k r (wI k r c) m = if m = wI k r c then Hb k c c else 0 := by sorry
