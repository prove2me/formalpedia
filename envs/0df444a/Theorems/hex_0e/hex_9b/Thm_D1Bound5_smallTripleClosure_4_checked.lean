-- Prove2me | Theorems.hex_0e.hex_9b.Thm_D1Bound5_smallTripleClosure_4_checked
-- name    : D1Bound5.smallTripleClosure_4_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:34:30.178771+00:00
-- url     : https://prove2.me/theorems/0e9b9d8c-af22-4d47-b6f8-5adb0e65f219
-- title:
--   Small Triple Closure 4 checked
-- statement:
--   Auxiliary result `smallTripleClosure_4_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleExtensionData4.lean, lines 129-132, SHA-256 7b8ce25ff2a1b1bdeba4661beb87f82d9ff11017abd334d7924447d166c581af. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_7c.hex_8c.Def_D1Bound5_SmallTripleExtensionData4_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000











theorem _root_.D1Bound5.smallTripleClosure_4_checked :
    pairClosureBool smallTripleAnchorA_4 smallTripleAnchorB_4
      (10^80) smallTriplePairClosure_4 = true := by sorry





end D1Bound5
end
