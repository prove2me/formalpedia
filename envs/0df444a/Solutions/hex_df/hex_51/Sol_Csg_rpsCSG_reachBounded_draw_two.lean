-- Prove2me | solution 1 for Csg.rpsCSG_reachBounded_draw_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:42:41.728438+00:00
-- url     : https://prove2.me/submissions/e7b3659f-2a5d-410c-835e-b512c304949c

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Theorems.hex_86.hex_d0.Thm_Csg_rpsCSG_reachBounded_draw_succ
import Theorems.hex_4b.hex_c6.Thm_Csg_rpsCSG_reachBounded_initial_one

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution : rpsCSG.reachBounded rpsGoalWin2 2 .draw = 1 / 3 := by
  rw [rpsCSG_reachBounded_draw_succ, rpsCSG_reachBounded_initial_one]
end Csg
