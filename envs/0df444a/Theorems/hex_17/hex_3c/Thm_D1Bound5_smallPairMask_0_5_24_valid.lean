-- Prove2me | Theorems.hex_17.hex_3c.Thm_D1Bound5_smallPairMask_0_5_24_valid
-- name    : D1Bound5.smallPairMask_0_5_24_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:36:26.005351+00:00
-- url     : https://prove2.me/theorems/173c37e3-85cc-49bd-b336-5846e1353ddf
-- title:
--   Validity of coordinate square mask smallPairMask_0_5_24
-- statement:
--   The mask `smallPairMask_0_5_24` accepts every square modulo 97 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 0 and ν = 5. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_0_5.lean, lines 128-130, SHA-256 7a1c66749a7296901da53a817667c58ea7753e9138d50b875e12f2fb9ceb15be. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_14.hex_ac.Def_D1Bound5_SmallPairSieve_0_5_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0










































































theorem _root_.D1Bound5.smallPairMask_0_5_24_valid : CoordinateSquareMaskValid 0 5 96 smallPairMask_0_5_24 := by sorry





end D1Bound5
end
