-- Prove2me | solution 1 for N4Code.swapVal01_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:22.271975+00:00
-- url     : https://prove2.me/submissions/37380d3f-76f7-4147-98ba-f8184887c19b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swapVal01 3 = 3 := by decide
end N4Code
