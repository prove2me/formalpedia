-- Prove2me | solution 3 for Scott1982.InfoSys.lamUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:02:10.983625+00:00
-- url     : https://prove2.me/submissions/09b01d41-9f65-4a0b-b352-18f4b6477409

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
theorem solution : lamUnfold A (lamDBot A) = SumToken.bot := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
