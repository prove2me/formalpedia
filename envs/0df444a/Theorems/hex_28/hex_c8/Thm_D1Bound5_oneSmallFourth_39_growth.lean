-- Prove2me | Theorems.hex_28.hex_c8.Thm_D1Bound5_oneSmallFourth_39_growth
-- name    : D1Bound5.oneSmallFourth_39_growth
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:02:52.053438+00:00
-- url     : https://prove2.me/theorems/28c8541a-833d-4ccd-bb66-cc1813d6ea0e
-- title:
--   Fourth-element norm bound for case 39
-- statement:
--   For the specified anchors a, b and s, every element z below the stated norm cutoff for which az + 1, bz + 1 and sz + 1 are squares satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData5.lean, lines 156-166, SHA-256 5c4d3dbb0b4b211a60602b6817a3d1f01003ce7efb46fbb3cb9a1abbd8a8cf83. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_1c.hex_a0.Def_D1Bound5_OneSmallFourthData5_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000























































theorem _root_.D1Bound5.oneSmallFourth_39_growth (z : QuadInt 0 6)
    (hz : z.norm < oneSmallTripleCutoff_39)
    (ha : ∃ q, q*q = oneSmallPairA_28*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_28*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_39*z+1) :
    z.norm ≤ 4*oneSmallPairB_28.norm*oneSmallTripleS_39.norm := by sorry

end D1Bound5
end
