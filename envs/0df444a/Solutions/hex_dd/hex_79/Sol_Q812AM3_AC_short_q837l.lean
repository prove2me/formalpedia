-- Prove2me | solution 1 for Q812AM3.AC.short_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:34.733199+00:00
-- url     : https://prove2.me/submissions/bc8a0d90-54f9-457a-b5a3-4cee06822f61

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.short_q837l_oai (c : AC env p s) (b : Bool) (h : metaShort p.st 1 = true) :
    8192 ≤ (s b).physMemAvail ∧ 8192 ≤ p.B ∧ nextReserveBytes p.st ≤ p.B ∧ VaRoom (s b).mem 1 p.B :=
  (c.pre b).2.2.2.2.2 h

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.AC.short_q837l_oai := @Q812AM3.AC.short_q837l_oai
