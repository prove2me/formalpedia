-- Prove2me | Theorems.hex_2b.hex_a3.Thm_D1Bound5_smallPairMask_1_6_22_valid
-- name    : D1Bound5.smallPairMask_1_6_22_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:36:35.73324+00:00
-- url     : https://prove2.me/theorems/2ba3559c-c083-4e7a-ac62-4f68cf4cca39
-- title:
--   Validity of coordinate square mask smallPairMask_1_6_22
-- statement:
--   The mask `smallPairMask_1_6_22` accepts every square modulo 83 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 6. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_6.lean, lines 118-120, SHA-256 a0d4837d188b69add6b5ce02fdb6e201af10251d67a713e6326c08a226549d2d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0




































































theorem _root_.D1Bound5.smallPairMask_1_6_22_valid : CoordinateSquareMaskValid 1 6 82 smallPairMask_1_6_22 := by sorry











end D1Bound5
end
