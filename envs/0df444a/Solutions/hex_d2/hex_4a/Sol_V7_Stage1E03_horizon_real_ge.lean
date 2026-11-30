-- Prove2me | solution 1 for V7.Stage1E03.horizon_real_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:18:51.873833+00:00
-- url     : https://prove2.me/submissions/0de5706f-c702-40ef-a64c-0ed3dfb7059e

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.e03PropDecidable
namespace V7.Stage1E03
theorem _root_.solution (eps M D : ℝ) :
    2 * Real.sqrt (M * D / eps) ≤ (horizon eps M D : ℝ) := by
  exact Nat.le_ceil _
end V7.Stage1E03
