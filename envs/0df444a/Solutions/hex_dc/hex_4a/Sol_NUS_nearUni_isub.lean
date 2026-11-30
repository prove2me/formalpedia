-- Prove2me | solution 1 for NUS.nearUni_isub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:28.844057+00:00
-- url     : https://prove2.me/submissions/7d3daa1d-5b2c-4c6f-ac43-1f6be9daf36d

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_36.hex_92.Thm_NUS_isub_apply

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {α : Type*} [DecidableEq α] {κ : Type*} {a b : α} {f : κ → α}
    (hf : Function.Injective f) :
    NearUni (fun c => isub a b (f c)) := by
  have hone : ∀ c, isub a b (f c) = 1 → f c = a := by
    intro c h
    rw [isub_apply] at h
    rcases eq_or_ne (f c) a with h1 | h1
    · exact h1
    · rw [if_neg h1] at h
      rcases eq_or_ne (f c) b with h2 | h2
      · rw [if_pos h2] at h; norm_num at h
      · rw [if_neg h2] at h; norm_num at h
  have hmone : ∀ c, isub a b (f c) = -1 → f c = b := by
    intro c h
    rw [isub_apply] at h
    rcases eq_or_ne (f c) b with h2 | h2
    · exact h2
    · rw [if_neg h2, sub_zero] at h
      rcases eq_or_ne (f c) a with h1 | h1
      · rw [if_pos h1] at h; norm_num at h
      · rw [if_neg h1] at h; norm_num at h
  refine ⟨fun c => ?_, fun c c' hc hc' => ?_, fun c c' hc hc' => ?_⟩
  · show isub a b (f c) = 1 ∨ isub a b (f c) = 0 ∨ isub a b (f c) = -1
    rw [isub_apply]
    rcases eq_or_ne (f c) a with h1 | h1 <;> rcases eq_or_ne (f c) b with h2 | h2
    · rw [if_pos h1, if_pos h2]; norm_num
    · rw [if_pos h1, if_neg h2]; norm_num
    · rw [if_neg h1, if_pos h2]; norm_num
    · rw [if_neg h1, if_neg h2]; norm_num
  · exact hf ((hone c hc).trans (hone c' hc').symm)
  · exact hf ((hmone c hc).trans (hmone c' hc').symm)
end NUS
