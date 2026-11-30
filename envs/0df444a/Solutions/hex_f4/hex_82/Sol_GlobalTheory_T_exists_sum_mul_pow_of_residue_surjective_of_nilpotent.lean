-- Prove2me | solution 1 for GlobalTheory.T.exists_sum_mul_pow_of_residue_surjective_of_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:47:49.390183+00:00
-- url     : https://prove2.me/submissions/e5d56bc8-fe26-4775-a8ef-875cbe9de3bb

import Mathlib
import Definitions.hex_a5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanPowersOfUniformizerOfNilpotent
import Mathlib
import Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanPowersOfUniformizerOfNilpotentStatement
import Theorems.hex_1b.hex_f0.Thm_GlobalTheory_span_powers_of_uniformizer_of_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C B : Type) [CommRing C] [CommRing B] (φ : C →+* B) (π : B) (L : C) (e m : ℕ), (∀ x : B, ∃ y : C, x - φ y ∈ Ideal.span {π}) → π ^ e ∈ Ideal.span {φ L} → φ L ^ m = 0 → ∀ x : B, ∃ c : Fin e → C, x = ∑ j, φ (c j) * π ^ (j : ℕ) := by
  first | exact @GlobalTheory.span_powers_of_uniformizer_of_nilpotent | exact GlobalTheory.span_powers_of_uniformizer_of_nilpotent | (intros; apply GlobalTheory.span_powers_of_uniformizer_of_nilpotent <;> assumption)
end _root_.GlobalTheory.T
