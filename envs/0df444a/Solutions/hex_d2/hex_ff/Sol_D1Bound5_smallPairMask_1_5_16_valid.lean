-- Prove2me | solution 1 for D1Bound5.smallPairMask_1_5_16_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:48:52.890001+00:00
-- url     : https://prove2.me/submissions/29cba65d-f2ee-433f-b12c-aed599b8758b

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_ab.hex_6a.Def_D1Bound5_CoordinateSquareMaskCheck_Definitions
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_a8.hex_ab.Def_D1Bound5_SmallPairSieve_1_5_Definitions
import Theorems.hex_5c.hex_ff.Thm_D1Bound5_coordinateSquareMaskCheck_sound

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0


















































theorem _root_.solution : CoordinateSquareMaskValid 1 5 58 smallPairMask_1_5_16 := by
  apply coordinateSquareMaskCheck_sound
  decide +kernel





























end D1Bound5
end
