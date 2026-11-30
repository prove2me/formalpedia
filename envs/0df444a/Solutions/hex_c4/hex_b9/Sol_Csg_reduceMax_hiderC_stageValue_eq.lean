-- Prove2me | solution 1 for Csg.reduceMax_hiderC_stageValue_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:05:22.656366+00:00
-- url     : https://prove2.me/submissions/774b9f52-c67e-4947-a87a-6825f53d0e02

import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
import Definitions.hex_8e.hex_6f.Def_Csg_Coalition
import Definitions.hex_d2.hex_77.Def_Csg_SkirmishFeintCoalition
import Theorems.hex_3d.hex_5a.Thm_Csg_reduceMax_hiderC_stageGame_eq
import Theorems.hex_f2.hex_55.Thm_Csg_MatrixGame_value_relabelCol
import Theorems.hex_14.hex_35.Thm_Csg_MatrixGame_value_relabelRow
import Theorems.hex_9f.hex_ab.Thm_Csg_stageValue_max_eq


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution (v : SkirmishState → ℝ) (vhide : v .hide = 1 / 2)
    (vhome : v .home = 1) (vwet : v .wet = 0) :
    (skirmishNCSG.reduceMax hiderC).stageValue .hide v = 1 / 2 := by
  unfold CSG.stageValue
  rw [reduceMax_hiderC_stageGame_eq, MatrixGame.value_relabelCol, MatrixGame.value_relabelRow]
  exact stageValue_max_eq v vhide vhome vwet
end Csg
