-- Prove2me | Theorems.hex_42.hex_4c.Thm_D1Bound5_smallPairFilter_7_checked
-- name    : D1Bound5.smallPairFilter_7_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:23.539997+00:00
-- url     : https://prove2.me/theorems/424c67e8-aeeb-47cc-a356-380f464bc224
-- title:
--   Small Pair Filter 7 checked
-- statement:
--   Auxiliary result `smallPairFilter_7_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphArithmetic7.lean, lines 13-15, SHA-256 0ef8f8f7ef4980a5fe56eb3d4d2cef1633b5b0a5f1a82e3a730cb933da8ef799. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_31.hex_0e.Def_D1Bound5_SmallPairGraphCheck_Definitions
import Definitions.hex_a3.hex_eb.Def_D1Bound5_SmallPairGraphInputs7_Definitions_001
import Definitions.hex_b6.hex_ca.Def_D1Bound5_SmallPairGraphInputs7_Definitions_002
import Definitions.hex_0b.hex_cc.Def_D1Bound5_SmallPairGraphInputs7_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.smallPairFilter_7_checked :
    largePairVertices smallPairA_7 smallPairB_7 smallPairClosure_7 = smallPairLarge_7 := by sorry



end D1Bound5
end
