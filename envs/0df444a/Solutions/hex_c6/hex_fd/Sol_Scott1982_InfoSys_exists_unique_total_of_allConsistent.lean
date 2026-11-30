-- Prove2me | solution 1 for Scott1982.InfoSys.exists_unique_total_of_allConsistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:41.014933+00:00
-- url     : https://prove2.me/submissions/dbe7d552-76f7-45e6-9cf2-86e61df5108d

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Theorems.hex_36.hex_6d.Thm_Scott1982_InfoSys_topElement_isTotal
import Theorems.hex_26.hex_87.Thm_Scott1982_InfoSys_eq_topElement_of_isTotal

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (h : sys.AllConsistent) :
    ∃! x : sys.Element, sys.IsTotal x :=
  ⟨sys.topElement h, ⟨sys.topElement_isTotal h, fun _ hy =>
    sys.eq_topElement_of_isTotal h hy⟩⟩
end Scott1982.InfoSys
