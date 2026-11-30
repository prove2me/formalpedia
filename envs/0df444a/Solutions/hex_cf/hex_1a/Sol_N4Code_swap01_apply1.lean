-- Prove2me | solution 1 for N4Code.swap01_apply1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:54.245859+00:00
-- url     : https://prove2.me/submissions/b1bbe242-b609-468f-95d2-cec80abcdf22

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swap01 1 = (0 : Fin 4) := by decide
end N4Code
