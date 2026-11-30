-- Prove2me | Theorems.hex_0e.hex_fa.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_closed
-- name    : Formalism.MainNotions.S.Inh.unitary_stabilizer_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:37.925859+00:00
-- url     : https://prove2.me/theorems/0efa25ca-01f0-5cac-8ca8-01baabd4f2b1
-- title:
--   Inh: unitary stabilizer closed
-- statement:
--   The Inh construction uses the unitary stabilizer closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1030-L1043
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1030-L1043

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
variable {k r}

theorem Formalism.MainNotions.S.Inh.unitary_stabilizer_closed (z : Fin (2 * r + k + 1) → ℂ) : IsClosed (UWset k r z) := by sorry
