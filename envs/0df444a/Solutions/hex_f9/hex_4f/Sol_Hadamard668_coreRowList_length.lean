-- Prove2me | solution 1 for Hadamard668.coreRowList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:07:44.623721+00:00
-- url     : https://prove2.me/submissions/5b895bff-36f2-44a8-82cd-f3298ac86dbf

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_cd.hex_e3.Thm_Hadamard668_leftRowList_length
import Theorems.hex_79.hex_f3.Thm_Hadamard668_baseBlockList_length

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a i : Nat} (ha : a < 4) :
    (coreRowList a i).length = 668 := by
  have h0 := baseBlockList_length ha (by omega : 0 < 4)
  have h1 := baseBlockList_length ha (by omega : 1 < 4)
  have h2 := baseBlockList_length ha (by omega : 2 < 4)
  have h3 := baseBlockList_length ha (by omega : 3 < 4)
  have hs0 : (shiftList (directionBit a 0) i (baseBlockList a 0)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, h0]
  have hs1 : (shiftList (directionBit a 1) i (baseBlockList a 1)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, h1]
  have hs2 : (shiftList (directionBit a 2) i (baseBlockList a 2)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, h2]
  have hs3 : (shiftList (directionBit a 3) i (baseBlockList a 3)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, h3]
  simp [coreRowList, leftRowList_length ha, hs0, hs1, hs2, hs3]
end Hadamard668
