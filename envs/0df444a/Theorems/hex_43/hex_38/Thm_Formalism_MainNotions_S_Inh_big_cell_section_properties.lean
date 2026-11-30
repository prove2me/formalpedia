-- Prove2me | Theorems.hex_43.hex_38.Thm_Formalism_MainNotions_S_Inh_big_cell_section_properties
-- name    : Formalism.MainNotions.S.Inh.big_cell_section_properties
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:25.829647+00:00
-- url     : https://prove2.me/theorems/4338c89c-4612-5d84-969e-ddde12aa03eb
-- title:
--   Inh: big cell section properties
-- statement:
--   The Inh construction uses the big cell section properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L662-L669
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L662-L669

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

theorem Formalism.MainNotions.S.Inh.big_cell_section_properties (k0 : ℕ) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ζ => bigCellSectionMatrix k0 ζ i j) {ζ : ℂ | 1 < Complex.normSq ζ}) ∧
    ∀ ζ : ℂ, 1 < Complex.normSq ζ → (bigCellSectionMatrix k0 ζ)ᴴ * Hb (k0 + 1) * bigCellSectionMatrix k0 ζ = Hb (k0 + 1) ∧
      herm (Hb (k0 + 1)) (bigCellSectionMatrix k0 ζ *ᵥ bvec (Fin.last (k0 + 1))) (bvec (Fin.last (k0 + 1))) = ζ := by sorry
