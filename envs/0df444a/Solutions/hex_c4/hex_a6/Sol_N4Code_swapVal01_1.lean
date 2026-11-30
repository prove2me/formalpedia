-- Prove2me | solution 1 for N4Code.swapVal01_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:19.845485+00:00
-- url     : https://prove2.me/submissions/63a1e993-ae82-407d-a1dc-e79b98e5652d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swapVal01 1 = 1 := by decide
end N4Code
