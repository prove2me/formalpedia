-- Prove2me | solution 1 for Sendov.B52_53.A_hi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:41:09.203802+00:00
-- url     : https://prove2.me/submissions/ac595bf9-3eb4-4a65-b289-ab6131c6dd5d

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_3b.hex_93.Def_Sendov_FiniteRange_Degree52_53

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B52_53
namespace Sendov.B52_53
theorem _root_.solution (α : ℝ) : A 53 α = 1 - 2 * α / 52 := by rw [A, M]; push_cast; ring
end Sendov.B52_53
