-- Prove2me | Theorems.hex_1e.hex_e4.Thm_D1Bound5_smallPairMask_1_8_18_valid
-- name    : D1Bound5.smallPairMask_1_8_18_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:37:32.857326+00:00
-- url     : https://prove2.me/theorems/1ee45766-a2ea-4061-a167-de120560c15e
-- title:
--   Validity of coordinate square mask smallPairMask_1_8_18
-- statement:
--   The mask `smallPairMask_1_8_18` accepts every square modulo 67 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 8. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_8.lean, lines 98-100, SHA-256 380989e40c875e6a4f2db650c09a50e5c724b19eff67f6343cbe03358ae7c4b3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_67.hex_ce.Def_D1Bound5_SmallPairSieve_1_8_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
























































theorem _root_.D1Bound5.smallPairMask_1_8_18_valid : CoordinateSquareMaskValid 1 8 66 smallPairMask_1_8_18 := by sorry























end D1Bound5
end
