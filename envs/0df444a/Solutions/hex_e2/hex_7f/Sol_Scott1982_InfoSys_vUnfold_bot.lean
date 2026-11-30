-- Prove2me | solution 1 for Scott1982.InfoSys.vUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:29:02.373895+00:00
-- url     : https://prove2.me/submissions/e4e82ba0-bf8a-4840-a195-7c3798edd886

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution : vUnfold .bot = prodBot vSystem vSystem := rfl
end Scott1982.InfoSys
