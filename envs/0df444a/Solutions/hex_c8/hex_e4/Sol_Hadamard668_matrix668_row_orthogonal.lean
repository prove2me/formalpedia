-- Prove2me | solution 1 for Hadamard668.matrix668_row_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:48:48.592802+00:00
-- url     : https://prove2.me/submissions/c9a27069-fadf-4d7e-a59a-f53e70092b56

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_03.hex_1c.Thm_Hadamard668_rowOfIndex_hamming_of_ne
import Theorems.hex_38.hex_99.Thm_Hadamard668_matrix668_row_dot_eq_hamming

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r s : Fin 668} (hne : r ≠ s) :
    (∑ c : Fin 668, matrix668 r c * matrix668 s c) = 0 := by
  rw [matrix668_row_dot_eq_hamming]
  have hd := rowOfIndex_hamming_of_ne r.isLt s.isLt (by
    intro h
    apply hne
    exact Fin.ext h)
  simp [hd]
end Hadamard668
