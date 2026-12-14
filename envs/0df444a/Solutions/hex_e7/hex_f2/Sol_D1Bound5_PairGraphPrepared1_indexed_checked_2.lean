-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared1.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.12726+00:00
-- url     : https://prove2.me/submissions/29a434a0-83aa-4cef-af8b-8c76eeb486e4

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
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_d2.hex_54.Def_D1Bound5_SmallPairGraphInputs1_Definitions_001
import Definitions.hex_82.hex_a3.Def_D1Bound5_SmallPairGraphWitnessData1_Definitions_001
import Definitions.hex_b7.hex_67.Def_D1Bound5_SmallPairGraphWitnessData1_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared1
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_1 smallPairB_1 anchorRoot
      (10^1100) smallPairClosure_1 witnesses destinations = true := by
  first | rfl | decide
