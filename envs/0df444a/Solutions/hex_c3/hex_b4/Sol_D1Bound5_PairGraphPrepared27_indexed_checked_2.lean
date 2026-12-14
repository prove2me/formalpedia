-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared27.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.533514+00:00
-- url     : https://prove2.me/submissions/ca1b30d3-843d-40c4-85e6-b850fd5ff629

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_74.hex_14.Def_D1Bound5_SmallPairGraphInputs27_Definitions_001
import Definitions.hex_26.hex_73.Def_D1Bound5_SmallPairGraphInputs27_Definitions_002
import Definitions.hex_38.hex_fe.Def_D1Bound5_SmallPairGraphWitnessData27_Definitions_001
import Definitions.hex_8f.hex_b3.Def_D1Bound5_SmallPairGraphWitnessData27_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared27
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_27 smallPairB_27 anchorRoot
      (10^1100) smallPairClosure_27 witnesses destinations = true := by
  first | rfl | decide
