-- Prove2me | solution 1 for N4Code.colVal_swapRows01_of_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:25.146365+00:00
-- url     : https://prove2.me/submissions/6eeff429-9934-4b6d-8b2e-42141da97888

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (hv : v ≤ 7) :
    colVal (rowPermute swap01
      (if 7 < colVal (rowPermute swap01 (colOfNat v)) then flipCol (colOfNat v)
        else colOfNat v)) = swapVal01 v := by
  interval_cases v <;> decide
end N4Code
