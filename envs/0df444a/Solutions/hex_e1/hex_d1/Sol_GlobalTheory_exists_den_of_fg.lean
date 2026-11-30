-- Prove2me | solution 1 for GlobalTheory.exists_den_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:54.167937+00:00
-- url     : https://prove2.me/submissions/74cff3ae-30a7-415d-b9bb-6e2daaa1827d

import Mathlib
import Definitions.hex_dd.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealInverseBoundedIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (I : Submodule A K) (hI : I.FG) :
    ∃ d : A, d ≠ 0 ∧ ∀ y ∈ I, ∃ a : A, algebraMap A K a = algebraMap A K d * y := by
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset A⁰ s
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha⟩ := h x hx
    exact ⟨a, by rw [ha]; exact Algebra.smul_def d x⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c * a, by rw [map_mul, ha, Algebra.smul_def]; ring⟩
end GlobalTheory
