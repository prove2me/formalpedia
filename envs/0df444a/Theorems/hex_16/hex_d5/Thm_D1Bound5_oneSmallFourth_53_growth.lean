-- Prove2me | Theorems.hex_16.hex_d5.Thm_D1Bound5_oneSmallFourth_53_growth
-- name    : D1Bound5.oneSmallFourth_53_growth
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:53:53.790423+00:00
-- url     : https://prove2.me/theorems/16d50e04-176f-4d7a-bb5f-1077e7bfa2ca
-- title:
--   Fourth-element norm bound for case 53
-- statement:
--   For the specified anchors a, b and s, every element z below the stated norm cutoff for which az + 1, bz + 1 and sz + 1 are squares satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData7.lean, lines 116-126, SHA-256 0b8e884d1ce5df34ee0ab1ba66c3c86b9f949af320f3ddb5bfe6edeaf2cec83c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_f5.hex_a1.Def_D1Bound5_OneSmallFourthData7_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000









































theorem _root_.D1Bound5.oneSmallFourth_53_growth (z : QuadInt 0 1)
    (hz : z.norm < oneSmallTripleCutoff_53)
    (ha : ∃ q, q*q = oneSmallPairA_38*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_38*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_53*z+1) :
    z.norm ≤ 4*oneSmallPairB_38.norm*oneSmallTripleS_53.norm := by sorry















end D1Bound5
end
