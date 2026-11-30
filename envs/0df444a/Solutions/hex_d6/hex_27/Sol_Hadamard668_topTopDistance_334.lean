-- Prove2me | solution 1 for Hadamard668.topTopDistance_334
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:20:54.390654+00:00
-- url     : https://prove2.me/submissions/b508183a-0705-473c-862c-1deac7912dc5

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_76.hex_09.Thm_Hadamard668_topTopList_check


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t u : Nat}
    (ht : t < 4) (hu : u < 4) (htu : t < u) :
    topTopDistanceList t u = 334 := by
  have houter := (List.all_eq_true.mp topTopList_check) t (by simp [ht])
  have hcell := (List.all_eq_true.mp houter) u (by simp [hu])
  have hbeq : (topTopDistanceList t u == 334) = true := by
    rw [if_pos (by simp [htu])] at hcell
    exact hcell
  exact beq_iff_eq.mp hbeq
end Hadamard668
