-- Prove2me | Theorems.hex_17.hex_41.Thm_D1Bound5_oneSmallFourth_28_growth
-- name    : D1Bound5.oneSmallFourth_28_growth
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:57:07.394583+00:00
-- url     : https://prove2.me/theorems/1741f605-1086-45e6-a035-df1b63828025
-- title:
--   Fourth-element norm bound for case 28
-- statement:
--   For the specified anchors a, b and s, every element z below the stated norm cutoff for which az + 1, bz + 1 and sz + 1 are squares satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData4.lean, lines 96-106, SHA-256 4656cd79395a32abd53f02e684e5c5c844ce36659be817581236fc238d0b2bc4. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_90.hex_c1.Def_D1Bound5_OneSmallFourthData4_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000


































theorem _root_.D1Bound5.oneSmallFourth_28_growth (z : QuadInt 1 1)
    (hz : z.norm < oneSmallTripleCutoff_28)
    (ha : ∃ q, q*q = oneSmallPairA_21*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_21*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_28*z+1) :
    z.norm ≤ 4*oneSmallPairB_21.norm*oneSmallTripleS_28.norm := by sorry






















end D1Bound5
end
