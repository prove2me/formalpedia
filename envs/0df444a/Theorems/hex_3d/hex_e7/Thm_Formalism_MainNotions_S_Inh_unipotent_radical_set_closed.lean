-- Prove2me | Theorems.hex_3d.hex_e7.Thm_Formalism_MainNotions_S_Inh_unipotent_radical_set_closed
-- name    : Formalism.MainNotions.S.Inh.unipotent_radical_set_closed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:07.253658+00:00
-- url     : https://prove2.me/theorems/3de7508a-a44e-5fa5-b7e7-573236f718c1
-- title:
--   Inh: unipotent radical set closed
-- statement:
--   The Inh construction uses the unipotent radical set closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1273-L1286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1273-L1286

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
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Inh.unipotent_radical_set_closed : IsClosed (Nset k r) := by sorry
