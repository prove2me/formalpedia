-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHit_le_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:36.21182+00:00
-- url     : https://prove2.me/submissions/fc8b924f-e7d7-44a9-b506-bb8e8e36819d

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_71.hex_98.Thm_SquareMaximality_ClosedWalk_firstHit_mem

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) : firstHit γ k hk ≤ n :=
  (mem_hitTimes.mp (firstHit_mem γ k hk)).1
end SquareMaximality.ClosedWalk
