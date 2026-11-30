-- Prove2me | Theorems.hex_12.hex_1c.Thm_D1Bound5_smallPairClosure_14_checked
-- name    : D1Bound5.smallPairClosure_14_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:26:42.687535+00:00
-- url     : https://prove2.me/theorems/121caa8d-6ace-4059-9ccc-48be40678a46
-- title:
--   Small Pair Closure 14 checked
-- statement:
--   Auxiliary result `smallPairClosure_14_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure14.lean, lines 13-17, SHA-256 94fca4ff6950805fa3785ac12519f42c7f8fcbfe725a15ee62eaab1eed9d6350. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_66.hex_89.Def_D1Bound5_SmallPairGraphInputs14_Definitions_001
import Definitions.hex_17.hex_f2.Def_D1Bound5_SmallPairGraphInputs14_Definitions_002

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared14



theorem _root_.D1Bound5.smallPairClosure_14_checked :
    pairClosureBool smallPairA_14 smallPairB_14
      (10^1100) smallPairClosure_14 = true := by sorry

end D1Bound5
end
