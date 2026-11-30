-- Prove2me | Theorems.hex_2e.hex_a6.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_haar_probability
-- name    : Formalism.MainNotions.S.Inh.unitary_stabilizer_haar_probability
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:23.435912+00:00
-- url     : https://prove2.me/theorems/2ea602be-5b6d-5921-ab8a-ea84482cfce8
-- title:
--   Inh: unitary stabilizer haar probability
-- statement:
--   The Inh construction uses the unitary stabilizer haar probability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1131-L1135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1131-L1135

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

theorem Formalism.MainNotions.S.Inh.unitary_stabilizer_haar_probability : ∃ μ : Measure (Mt k r), Formalism.MainNotions.S.IsHaarOn (UWset k r (bvec (wI k r (Fin.last k)))) μ ∧
    μ Set.univ = 1 := by sorry
