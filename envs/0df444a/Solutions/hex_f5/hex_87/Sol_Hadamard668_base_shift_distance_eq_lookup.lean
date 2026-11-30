-- Prove2me | solution 1 for Hadamard668.base_shift_distance_eq_lookup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:12:57.620805+00:00
-- url     : https://prove2.me/submissions/9ce3afb4-d081-4e39-917c-57daf7f32832

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_79.hex_f3.Thm_Hadamard668_baseBlockList_length
import Theorems.hex_90.hex_d9.Thm_Hadamard668_baseDistanceList_eq_hamming
import Theorems.hex_bf.hex_65.Thm_Hadamard668_baseDistanceList_eq_lookup
import Theorems.hex_f2.hex_ac.Thm_Hadamard668_hammingInt_shift_reduced


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a b q i j : Nat}
    (ha : a < 4) (hb : b < 4) (hq : q < 4)
    (hi : i < 166) :
    hammingInt (shiftList (directionBit a q) i (baseBlockList a q))
        (shiftList (directionBit b q) j (baseBlockList b q)) =
      baseLookupList a b q false
        (relativeOffset (directionBit a q) (directionBit b q) 166 i j) := by
  let r := relativeOffset (directionBit a q) (directionBit b q) 166 i j
  have hred := hammingInt_shift_reduced
    (xs := baseBlockList a q) (ys := baseBlockList b q)
    (n := 166) (i := i) (j := j)
    (baseBlockList_length ha hq) (baseBlockList_length hb hq)
    (by omega) (directionBit a q) (directionBit b q)
  have hr : r % 166 < 166 := Nat.mod_lt _ (by omega)
  have hrot : (baseBlockList b q).rotate (r % 166) =
      (baseBlockList b q).rotate r := by
    simpa [r, baseBlockList_length hb hq] using
      (List.rotate_mod (baseBlockList b q) r)
  calc
    hammingInt (shiftList (directionBit a q) i (baseBlockList a q))
        (shiftList (directionBit b q) j (baseBlockList b q)) =
      hammingInt (baseBlockList a q)
        ((baseBlockList b q).rotate r) := hred
    _ = hammingInt (baseBlockList a q)
        (shiftList false (r % 166) (baseBlockList b q)) := by
      have h := congrArg (hammingInt (baseBlockList a q)) hrot.symm
      simpa [shiftList] using h
    _ = baseDistanceList a b q false (r % 166) := by
      symm
      exact baseDistanceList_eq_hamming hr
    _ = baseLookupList a b q false (r % 166) := by
      exact baseDistanceList_eq_lookup ha hb hq hr
    _ = baseLookupList a b q false r := by
      simp [baseLookupList, r]
end Hadamard668
