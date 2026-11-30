-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.germ_radial_part_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:43:26.825238+00:00
-- url     : https://prove2.me/submissions/70d345d6-80a7-45e9-9d83-59801815935f

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_71.hex_74.Thm_Formalism_MainNotions_S_Inh_germ_radial_part_eq_of_local_picture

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
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (L : Lev) (hw : RadialOperatorsWellDefinedOnGerms L) (Y : ℂ) (a b : Fin 2) (V : Set (Fin (L.r + 1) → ℂ))
    (hV : IsOpen V) : LocalOn V (germRadialPart L Y a b) := by
  intro φ ψ hφψ x hx
  by_cases h : ∃ J, J ∈ L.KKop ∧ ∃ U : Set (Fin (L.r + 1) → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ L.BD ∧ ∀ y ∈ U, φ y = L.B J y
  · obtain ⟨J, hJ, U, hU, hxU, hUB, hφ⟩ := h
    rw [germ_radial_part_eq_of_local_picture L hw Y a b φ x J hJ U hU hxU hUB hφ,
      germ_radial_part_eq_of_local_picture L hw Y a b ψ x J hJ (U ∩ V) (hU.inter hV) ⟨hxU, hx⟩ (fun y hy => hUB hy.1)
        (fun y hy => (hφψ y hy.2).symm.trans (hφ y hy.1))]
  · have h' : ¬ ∃ J, J ∈ L.KKop ∧ ∃ U : Set (Fin (L.r + 1) → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ L.BD ∧
        ∀ y ∈ U, ψ y = L.B J y := by
      rintro ⟨J, hJ, U, hU, hxU, hUB, hψ⟩
      exact h ⟨J, hJ, U ∩ V, hU.inter hV, ⟨hxU, hx⟩, fun y hy => hUB hy.1,
        fun y hy => (hφψ y hy.2).trans (hψ y hy.1)⟩
    unfold germRadialPart
    rw [dif_neg h, dif_neg h']
end Formalism.MainNotions.S.Inh
