-- Prove2me | solution 1 for Csg.rpsCSG_stageValue_win1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:25:43.725508+00:00
-- url     : https://prove2.me/submissions/7018a1e6-6b3c-4f74-8b3e-ea8104001993

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Theorems.hex_69.hex_29.Thm_Csg_MatrixGame_value_eq_of_forall_eq
import Theorems.hex_17.hex_87.Thm_Csg_rpsCSG_expect_win1
import Theorems.hex_6d.hex_08.Thm_Csg_CSG_bwInd_zero
import Theorems.hex_58.hex_9f.Thm_Csg_CSG_reachBounded_zero
attribute [local simp] Csg.CSG.bwInd_zero
attribute [local simp] Csg.CSG.reachBounded_zero



set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution (v : RPSState → ℝ) : rpsCSG.stageValue .win1 v = v .win1 := by
  have hA : ∀ a1 a2, (rpsCSG.stageGame .win1 v).A a1 a2 = v .win1 := by
    intro a1 a2
    change rpsCSG.r .win1 a1 a2 + rpsCSG.expect .win1 a1 a2 v = v .win1
    rw [rpsCSG_expect_win1]
    simp [rpsCSG, rpsR]
  exact (rpsCSG.stageGame .win1 v).value_eq_of_forall_eq hA
end Csg
