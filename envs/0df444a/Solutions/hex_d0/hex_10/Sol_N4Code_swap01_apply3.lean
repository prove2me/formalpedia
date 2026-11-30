-- Prove2me | solution 1 for N4Code.swap01_apply3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:24.030877+00:00
-- url     : https://prove2.me/submissions/dcf44ad1-a88b-4f46-a86c-fa2386ed873f

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swap01 3 = (3 : Fin 4) := by decide
end N4Code
