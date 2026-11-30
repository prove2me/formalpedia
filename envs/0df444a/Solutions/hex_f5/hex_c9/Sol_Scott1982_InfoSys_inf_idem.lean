-- Prove2me | solution 1 for Scott1982.InfoSys.inf_idem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:27.082283+00:00
-- url     : https://prove2.me/submissions/e82487c3-9030-495c-8783-223f560cbc89

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Theorems.hex_c9.hex_b9.Thm_Scott1982_InfoSys_le_iff_inf_eq

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) : sys.inf x x = x :=
  (sys.le_iff_inf_eq (y := x)).1 (le_refl x)
end Scott1982.InfoSys
