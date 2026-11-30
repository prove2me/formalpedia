-- Prove2me | Theorems.hex_10.hex_32.Thm_Formalism_MainNotions_S_Inh_unitary_group_inv_mem
-- name    : Formalism.MainNotions.S.Inh.unitary_group_inv_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:09.67027+00:00
-- url     : https://prove2.me/theorems/10327d6b-fc1b-5a37-9528-cd664389379d
-- title:
--   Inh: unitary group inv mem
-- statement:
--   The Inh construction uses the unitary group inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1258-L1271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1258-L1271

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

theorem Formalism.MainNotions.S.Inh.unitary_group_inv_mem (a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (ha : a ∈ UH (Hpk k r)) :
    Hpk k r * aᴴ * Hpk k r ∈ UH (Hpk k r) ∧ (Hpk k r * aᴴ * Hpk k r) * a = 1 := by sorry
