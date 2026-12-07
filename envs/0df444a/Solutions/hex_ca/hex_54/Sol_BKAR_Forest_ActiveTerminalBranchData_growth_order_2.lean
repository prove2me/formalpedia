-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.growth_order
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:39.814195+00:00
-- url     : https://prove2.me/submissions/d297e6c2-9222-48da-b9cb-124875293338

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution (data : ActiveTerminalBranchData F)
    (e : {e // e ∈ F.activeEdges}) :
    (data.growth e).order = e.val :: (data.tail e).order := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
