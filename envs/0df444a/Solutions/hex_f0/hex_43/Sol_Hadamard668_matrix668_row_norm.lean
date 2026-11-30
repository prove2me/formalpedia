-- Prove2me | solution 1 for Hadamard668.matrix668_row_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:48:47.6267+00:00
-- url     : https://prove2.me/submissions/f5fa2f7b-e41a-4832-a1ca-d01f21c7c05c

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_e7.hex_f3.Thm_Hadamard668_hammingInt_self
import Theorems.hex_38.hex_99.Thm_Hadamard668_matrix668_row_dot_eq_hamming

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution (r : Fin 668) :
    (∑ c : Fin 668, matrix668 r c * matrix668 r c) = 668 := by
  rw [matrix668_row_dot_eq_hamming, hammingInt_self]
  norm_num
end Hadamard668
