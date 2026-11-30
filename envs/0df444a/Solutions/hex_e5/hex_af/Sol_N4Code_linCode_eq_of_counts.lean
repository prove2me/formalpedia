-- Prove2me | solution 1 for N4Code.linCode_eq_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:08.81749+00:00
-- url     : https://prove2.me/submissions/6cec1c18-8dbc-48af-9f1a-cf4789620792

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
theorem _root_.solution {n : ℕ} {a b c x y z : ℕ} (ha : a = x) (hb : b = y) (hc : c = z)
    (hsum : a + b + c = n) (hsum' : x + y + z = n) :
    linCode a b c hsum = linCode x y z hsum' := by
  subst x
  subst y
  subst z
  rfl
end N4Code
