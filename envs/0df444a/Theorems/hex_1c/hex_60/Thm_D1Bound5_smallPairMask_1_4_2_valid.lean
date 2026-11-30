-- Prove2me | Theorems.hex_1c.hex_60.Thm_D1Bound5_smallPairMask_1_4_2_valid
-- name    : D1Bound5.smallPairMask_1_4_2_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:35:33.553954+00:00
-- url     : https://prove2.me/theorems/1c607f08-deec-447f-bc10-dc3af24160f2
-- title:
--   Validity of coordinate square mask smallPairMask_1_4_2
-- statement:
--   The mask `smallPairMask_1_4_2` accepts every square modulo 5 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 4. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_4.lean, lines 18-20, SHA-256 288ffe9f02afbba2c795f7e67434735805e85f62160458afe593f90ec72631e5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_11.hex_29.Def_D1Bound5_SmallPairSieve_1_4_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0








theorem _root_.D1Bound5.smallPairMask_1_4_2_valid : CoordinateSquareMaskValid 1 4 4 smallPairMask_1_4_2 := by sorry







































































end D1Bound5
end
