-- Prove2me | Theorems.hex_0c.hex_ae.Thm_D1Bound5_smallPairMask_0_6_8_valid
-- name    : D1Bound5.smallPairMask_0_6_8_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:35:00.038975+00:00
-- url     : https://prove2.me/theorems/0cae4188-c5ec-4470-9044-939e52ac6d7f
-- title:
--   Validity of coordinate square mask smallPairMask_0_6_8
-- statement:
--   The mask `smallPairMask_0_6_8` accepts every square modulo 23 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 0 and ν = 6. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_0_6.lean, lines 48-50, SHA-256 039d6ed0595df155d20a4352a6e96fcb683b909e3c29c990bf40514bd1a3371d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_b4.hex_42.Def_D1Bound5_SmallPairSieve_0_6_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0


























theorem _root_.D1Bound5.smallPairMask_0_6_8_valid : CoordinateSquareMaskValid 0 6 22 smallPairMask_0_6_8 := by sorry





















































end D1Bound5
end
