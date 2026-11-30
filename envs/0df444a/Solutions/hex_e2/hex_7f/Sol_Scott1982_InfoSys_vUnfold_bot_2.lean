-- Prove2me | solution 2 for Scott1982.InfoSys.vUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:04.423845+00:00
-- url     : https://prove2.me/submissions/0d47923f-0fcb-4797-9b9c-0552bc6f13d5

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem solution : vUnfold .bot = prodBot vSystem vSystem := rfl
