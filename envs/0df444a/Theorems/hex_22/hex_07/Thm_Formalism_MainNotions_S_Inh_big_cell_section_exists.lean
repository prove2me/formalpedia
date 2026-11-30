-- Prove2me | Theorems.hex_22.hex_07.Thm_Formalism_MainNotions_S_Inh_big_cell_section_exists
-- name    : Formalism.MainNotions.S.Inh.big_cell_section_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:05:11.257053+00:00
-- url     : https://prove2.me/theorems/2207c5b5-eac9-457b-96e1-c674d9ffb6e1
-- title:
--   Inh: big cell section exists
-- statement:
--   The Inh construction uses the big cell section exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L816-L860
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L816-L860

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

theorem Formalism.MainNotions.S.Inh.big_cell_section_exists (k0 r : ℕ) (z z' : Vec k0 r) (hT : 0 < Tz (k0 + 1) r z) (hT' : 0 < Tz (k0 + 1) r z')
    (hf : ∃ g, Formalism.MainNotions.S.IsFrameW (k0 + 1) r z g) (hf' : ∃ g, Formalism.MainNotions.S.IsFrameW (k0 + 1) r z' g) :
    ∃ μsec, IsSection (k0 + 1) r z z' μsec := by sorry
