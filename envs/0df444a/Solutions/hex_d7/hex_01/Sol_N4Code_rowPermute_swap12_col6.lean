-- Prove2me | solution 1 for N4Code.rowPermute_swap12_col6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:28:23.603061+00:00
-- url     : https://prove2.me/submissions/8c647d38-ba6f-4505-9d19-30855f5e84c5

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : rowPermute swap12 col6 = col6 := by decide
end N4Code
