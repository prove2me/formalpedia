-- Prove2me | solution 1 for Hadamard668.hammingInt_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:21:16.381656+00:00
-- url     : https://prove2.me/submissions/1db07766-1700-4b8e-a92a-8d08cccf793d

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_b6.hex_5d.Thm_Hadamard668_hammingInt_cons

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution (xs : List ℤ) : hammingInt xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [hammingInt_cons, ih]
      simp
end Hadamard668
