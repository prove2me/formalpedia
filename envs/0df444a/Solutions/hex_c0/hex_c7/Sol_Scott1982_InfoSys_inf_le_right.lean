-- Prove2me | solution 1 for Scott1982.InfoSys.inf_le_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:12:22.166039+00:00
-- url     : https://prove2.me/submissions/e60fc39f-334c-43c0-b265-dca4429f08bf

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x y : sys.Element) : sys.inf x y ≤ y :=
  Set.inter_subset_right
end Scott1982.InfoSys
