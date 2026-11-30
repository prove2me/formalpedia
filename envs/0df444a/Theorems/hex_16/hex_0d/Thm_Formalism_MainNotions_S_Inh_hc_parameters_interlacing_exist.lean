-- Prove2me | Theorems.hex_16.hex_0d.Thm_Formalism_MainNotions_S_Inh_hc_parameters_interlacing_exist
-- name    : Formalism.MainNotions.S.Inh.hc_parameters_interlacing_exist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:12.138129+00:00
-- url     : https://prove2.me/theorems/160dda6c-2a0b-4ca1-b394-90724501d271
-- title:
--   Inh: hc parameters interlacing exist
-- statement:
--   The Inh construction uses the hc parameters interlacing exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L552-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L552-L586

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

theorem Formalism.MainNotions.S.Inh.hc_parameters_interlacing_exist (k0 : ℕ) : ∃ (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ), IsHCParam u ∧ IsHCParam u' ∧
    (∀ i, ∃ m : ℤ, u i - u' i = m) ∧ Formalism.MainNotions.S.IsCutS u u' I ∧ ∃ ρ : Fin k0 → ℝ, Interlace u ρ ∧ Interlace u' ρ := by sorry
