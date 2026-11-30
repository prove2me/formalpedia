-- Prove2me | solution 1 for N4Code.rowPermute_swap23_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:36.313496+00:00
-- url     : https://prove2.me/submissions/1aa0dafb-af60-41b5-8c37-19609c909b7d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution :
    rowPermute (Equiv.swap (2 : Fin 4) (3 : Fin 4)) col3 = col3 := by
  decide
end N4Code
