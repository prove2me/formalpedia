-- Prove2me | Theorems.hex_3c.hex_9f.Thm_GlobalTheory_ringHom_exists_sep_of_moduleFinite_int
-- name    : GlobalTheory.ringHom_exists_sep_of_moduleFinite_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:59.578994+00:00
-- url     : https://prove2.me/theorems/3c9f37b1-6495-49a3-9c65-42b9e4e037b0
-- title:
--   Global Theory: ring Hom exists sep of module Finite int
-- statement:
--   The Global Theory construction uses the ring Hom exists sep of module Finite int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L166-L175

import Mathlib
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.ringHom_exists_sep_of_moduleFinite_int : ∀ (k : Type) [Field k] (C : Type) [CommRing C]
    [Module.Finite ℤ C] (S : Finset (C →+* k)) (χ₀ : C →+* k),
    ∃ c : C, ∀ χ ∈ S, χ ≠ χ₀ → χ c ≠ χ₀ c := by sorry
