-- Prove2me | solution 2 for D1Bound5.PairLightClosurePrepared21.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.694112+00:00
-- url     : https://prove2.me/submissions/32aa6b99-9d6b-43c5-94aa-f19d31ca270f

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
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_8a.hex_f5.Def_D1Bound5_SmallPairGraphInputs21_Definitions_001
import Definitions.hex_21.hex_b4.Def_D1Bound5_SmallPairGraphInputs21_Definitions_002
import Definitions.hex_47.hex_12.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_001
import Definitions.hex_41.hex_f7.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairIndexedWitnessesCheckedBool smallPairA_21 smallPairB_21 PairGraphPrepared21.anchorRoot
      (10^1100) smallPairClosure_21 PairGraphPrepared21.witnesses PairGraphPrepared21.destinations = true := by
  first | rfl | decide
