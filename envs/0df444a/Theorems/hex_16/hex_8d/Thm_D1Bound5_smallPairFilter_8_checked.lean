-- Prove2me | Theorems.hex_16.hex_8d.Thm_D1Bound5_smallPairFilter_8_checked
-- name    : D1Bound5.smallPairFilter_8_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:32.902315+00:00
-- url     : https://prove2.me/theorems/168dbdb7-6f6a-4a88-9c50-80cd0e005c8f
-- title:
--   Small Pair Filter 8 checked
-- statement:
--   Auxiliary result `smallPairFilter_8_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphArithmetic8.lean, lines 13-15, SHA-256 73c866b30f2259ad270c62db2a98f7c0eb405570a993e05329f30c99b472202a. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_88.hex_36.Def_D1Bound5_SmallPairGraphInputs8_Definitions_001
import Definitions.hex_2d.hex_59.Def_D1Bound5_SmallPairGraphInputs8_Definitions_002
import Definitions.hex_0a.hex_95.Def_D1Bound5_SmallPairGraphInputs8_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.smallPairFilter_8_checked :
    largePairVertices smallPairA_8 smallPairB_8 smallPairClosure_8 = smallPairLarge_8 := by sorry



end D1Bound5
end
