-- Prove2me | Theorems.hex_17.hex_bc.Thm_D1Bound5_oneSmallThirds_10_complete
-- name    : D1Bound5.oneSmallThirds_10_complete
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:25:06.247273+00:00
-- url     : https://prove2.me/theorems/17bcc7bd-2cbb-4768-a455-d08bacb676df
-- title:
--   One Small Thirds 10 complete
-- statement:
--   Auxiliary result `oneSmallThirds_10_complete` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/OneSmallThirdData.lean, lines 187-193, SHA-256 1a99812615576213a57446af3223d15f39986fed5a03e5b58ab6c3210a77a7c2. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000























































































theorem _root_.D1Bound5.oneSmallThirds_10_complete (s : QuadInt 1 1) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_10.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_10) (hb : s ≠ oneSmallPairB_10)
    (hpair : PairExtension oneSmallPairA_10 oneSmallPairB_10 s) : s ∈ oneSmallThirds_10 := by sorry









































































































































































































































end D1Bound5
end
