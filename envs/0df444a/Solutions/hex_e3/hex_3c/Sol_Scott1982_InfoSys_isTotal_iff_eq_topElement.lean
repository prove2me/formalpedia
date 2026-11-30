-- Prove2me | solution 1 for Scott1982.InfoSys.isTotal_iff_eq_topElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:15.124138+00:00
-- url     : https://prove2.me/submissions/9c8dc4fb-dbb1-4d13-ba4b-5101f22dec77

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Theorems.hex_36.hex_6d.Thm_Scott1982_InfoSys_topElement_isTotal
import Theorems.hex_26.hex_87.Thm_Scott1982_InfoSys_eq_topElement_of_isTotal

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (h : sys.AllConsistent) {x : sys.Element} :
    sys.IsTotal x ↔ x = sys.topElement h :=
  ⟨sys.eq_topElement_of_isTotal h, fun hx => hx ▸ sys.topElement_isTotal h⟩
end Scott1982.InfoSys
