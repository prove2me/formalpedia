-- Prove2me | solution 3 for Scott1982.InfoSys.vUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:02:10.737816+00:00
-- url     : https://prove2.me/submissions/ca8f50da-b486-452a-9ddd-7ce52c1fcfda

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
theorem solution : vUnfold .bot = prodBot vSystem vSystem := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
