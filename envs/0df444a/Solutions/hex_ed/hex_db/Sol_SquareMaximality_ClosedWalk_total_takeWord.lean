-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.total_takeWord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:35:53.484158+00:00
-- url     : https://prove2.me/submissions/2dac1a1c-2668-4ccc-9b56-b80b6fe41745

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_da.hex_cc.Thm_SquareMaximality_ClosedWalk_position_takeWord

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t : ℕ} (ω : Word n) (ht : t ≤ n) :
    total (takeWord ω ht) = position ω t := by
  rw [← position_length, position_takeWord ω ht le_rfl]
end SquareMaximality.ClosedWalk
