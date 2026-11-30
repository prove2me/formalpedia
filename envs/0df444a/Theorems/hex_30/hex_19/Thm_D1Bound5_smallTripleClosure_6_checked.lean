-- Prove2me | Theorems.hex_30.hex_19.Thm_D1Bound5_smallTripleClosure_6_checked
-- name    : D1Bound5.smallTripleClosure_6_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:37:01.887026+00:00
-- url     : https://prove2.me/theorems/30194172-cd4d-4402-a1da-7ff4542467b4
-- title:
--   Small Triple Closure 6 checked
-- statement:
--   Auxiliary result `smallTripleClosure_6_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleExtensionData6.lean, lines 136-139, SHA-256 36f224d3730e31a0a51a42e087cb11043ed4d384f831a7959f50bfd1ed91e3aa. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_1e.hex_67.Def_D1Bound5_SmallTripleExtensionData6_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000











theorem _root_.D1Bound5.smallTripleClosure_6_checked :
    pairClosureBool smallTripleAnchorA_6 smallTripleAnchorB_6
      (10^80) smallTriplePairClosure_6 = true := by sorry





end D1Bound5
end
