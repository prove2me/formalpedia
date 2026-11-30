-- Prove2me | solution 1 for Hadamard668.hammingInt_shift_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:50:53.780233+00:00
-- url     : https://prove2.me/submissions/11da3c89-07a9-4393-a786-4b5e9a6eb0fc

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Theorems.hex_cb.hex_98.Thm_Hadamard668_hammingInt_rotate_common

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs ys : List ℤ}
    (hx : xs.length = n) (hy : ys.length = n)
    (hi : i ≤ n) (d1 d2 : Bool) :
    hammingInt (shiftList d1 i xs) (shiftList d2 j ys) =
      hammingInt xs (ys.rotate (relativeOffset d1 d2 n i j)) := by
  cases d1 <;> cases d2
  · have h := hammingInt_rotate_common (xs := shiftList false i xs)
      (ys := shiftList false j ys) (k := n - i) (by simp [shiftList, hx, hy])
    have hxrot : xs.rotate n = xs := by simp [← hx]
    simpa [shiftList, relativeOffset, hx, hy, List.rotate_rotate,
      Nat.add_sub_of_le hi, hxrot] using h.symm
  · have h := hammingInt_rotate_common (xs := shiftList false i xs)
      (ys := shiftList true j ys) (k := n - i) (by simp [shiftList, hx, hy])
    have hxrot : xs.rotate n = xs := by simp [← hx]
    simpa [shiftList, relativeOffset, hx, hy, List.rotate_rotate,
      Nat.add_sub_of_le hi, hxrot] using h.symm
  · have h := hammingInt_rotate_common (xs := shiftList true i xs)
      (ys := shiftList false j ys) (k := i) (by simp [shiftList, hx, hy])
    have hxrot : xs.rotate n = xs := by simp [← hx]
    simpa [shiftList, relativeOffset, hx, hy, List.rotate_rotate,
      Nat.sub_add_cancel hi, hxrot] using h.symm
  · have h := hammingInt_rotate_common (xs := shiftList true i xs)
      (ys := shiftList true j ys) (k := i) (by simp [shiftList, hx, hy])
    have hxrot : xs.rotate n = xs := by simp [← hx]
    simpa [shiftList, relativeOffset, hx, hy, List.rotate_rotate,
      Nat.sub_add_cancel hi, hxrot] using h.symm
end Hadamard668
