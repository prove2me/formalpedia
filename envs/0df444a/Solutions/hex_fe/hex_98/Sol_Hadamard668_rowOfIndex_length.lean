-- Prove2me | solution 1 for Hadamard668.rowOfIndex_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:16:29.473639+00:00
-- url     : https://prove2.me/submissions/4da2fa00-489e-4f3b-8dc5-c9a998cfece0

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_57.hex_5f.Thm_Hadamard668_topRowList_length
import Theorems.hex_f9.hex_4f.Thm_Hadamard668_coreRowList_length
import Theorems.hex_9c.hex_0c.Thm_Hadamard668_row_core_bounds

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r : Nat} (hr : r < 668) :
    (rowOfIndex r).length = 668 := by
  by_cases htop : r < 4
  · simp [rowOfIndex, htop, topRowList_length htop]
  · have hb := row_core_bounds (by omega) hr
    simp [rowOfIndex, htop, coreRowList_length hb.1]
end Hadamard668
