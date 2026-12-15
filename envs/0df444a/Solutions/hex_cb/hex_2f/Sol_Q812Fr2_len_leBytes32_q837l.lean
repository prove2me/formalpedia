-- Prove2me | solution 1 for Q812Fr2.len_leBytes32_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:20.097478+00:00
-- url     : https://prove2.me/submissions/9ccfb145-ab54-4156-a408-5508db306167

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section
-- module Solutions.Q837L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

theorem len_leBytes32_q837l_oai (v : BitVec 32) : (leBytes32 v).length = 4 := rfl

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

theorem solution : type_of% @Q812Fr2.len_leBytes32_q837l_oai := @Q812Fr2.len_leBytes32_q837l_oai
