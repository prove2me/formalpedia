-- Prove2me | solution 1 for Hadamard668.matrix668_row_dot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:25:49.705838+00:00
-- url     : https://prove2.me/submissions/43fd6248-e839-4519-a7e5-9e6a5b1b256a

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_37.hex_1d.Thm_Hadamard668_fin_sum_intDot
import Theorems.hex_fe.hex_98.Thm_Hadamard668_rowOfIndex_length

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r s : Fin 668} :
    (∑ c : Fin 668, matrix668 r c * matrix668 s c) =
      intDot (rowOfIndex r.1) (rowOfIndex s.1) := by
  change (∑ c : Fin 668,
      (rowOfIndex r.1)[c.1]! * (rowOfIndex s.1)[c.1]!) = _
  exact fin_sum_intDot (rowOfIndex_length r.isLt)
    (rowOfIndex_length s.isLt)
end Hadamard668
