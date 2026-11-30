-- Prove2me | Theorems.hex_06.hex_e5.Thm_GlobalTheory_FlatTypeOneOne_per_im
-- name    : GlobalTheory.FlatTypeOneOne.per_im
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:27:57.393505+00:00
-- url     : https://prove2.me/theorems/06e5d542-f509-42df-b9c7-e32edce83c0c
-- title:
--   Flat Type One One: per im
-- statement:
--   The Flat Type One One construction uses the per im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L27-L29

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatTypeOneOne

theorem GlobalTheory.FlatTypeOneOne.per_im {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fl g) :
    (fun i => (per τ u i).im) = (fun i => u (Sum.inl i)) ᵥ* τ.map Complex.im := by sorry
