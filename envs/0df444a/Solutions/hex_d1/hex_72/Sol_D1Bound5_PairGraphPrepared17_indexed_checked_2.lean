-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared17.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.413233+00:00
-- url     : https://prove2.me/submissions/6dfb0d9d-64b1-426a-909d-0020c10c5e4b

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
import Definitions.hex_db.hex_33.Def_D1Bound5_SmallPairGraphInputs17_Definitions_001
import Definitions.hex_96.hex_fb.Def_D1Bound5_SmallPairGraphWitnessData17_Definitions_001
import Definitions.hex_f1.hex_b1.Def_D1Bound5_SmallPairGraphWitnessData17_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared17
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 witnesses destinations = true := by
  first | rfl | decide
