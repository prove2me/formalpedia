-- Prove2me | solution 1 for Hadamard668.intDot_hamming_signs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:19:03.745797+00:00
-- url     : https://prove2.me/submissions/9fd1f731-2b95-4210-9d3c-1fbf9c3f239d

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_6c.hex_bd.Thm_Hadamard668_intDot_cons
import Theorems.hex_b6.hex_5d.Thm_Hadamard668_hammingInt_cons

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs ys : List ℤ}
    (hx : ∀ x ∈ xs, x = -1 ∨ x = 1)
    (hy : ∀ y ∈ ys, y = -1 ∨ y = 1)
    (h : xs.length = ys.length) :
    intDot xs ys = (xs.length : ℤ) - 2 * hammingInt xs ys := by
  induction xs generalizing ys with
  | nil => simp [intDot, hammingInt]
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons] at h ⊢
          have hx' := hx x (by simp)
          have hy' := hy y (by simp)
          have hxs : ∀ z ∈ xs, z = -1 ∨ z = 1 := by
            intro z hz
            exact hx z (by simp [hz])
          have hys : ∀ z ∈ ys, z = -1 ∨ z = 1 := by
            intro z hz
            exact hy z (by simp [hz])
          have ih' := ih hxs hys (by omega)
          have hlenz : (xs.length : ℤ) = (ys.length : ℤ) := by
            exact_mod_cast (by omega : xs.length = ys.length)
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
            rw [intDot_cons, hammingInt_cons, ih'] <;>
            simp [hlenz] <;>
            ring
end Hadamard668
