-- Prove2me | solution 1 for Scott1982.InfoSys.le_join_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:17:18.391903+00:00
-- url     : https://prove2.me/submissions/1d80a209-6eb1-4e4b-8c07-f7e28ffd7b06

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Theorems.hex_e1.hex_40.Thm_Scott1982_InfoSys_subset_deductiveClosure

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x y : sys.Element)
    (h : sys.IsFinitelyConsistent (x.carrier ∪ y.carrier)) : y ≤ sys.join x y h :=
  fun _a ha => sys.subset_deductiveClosure _ h (Or.inr ha)
end Scott1982.InfoSys
