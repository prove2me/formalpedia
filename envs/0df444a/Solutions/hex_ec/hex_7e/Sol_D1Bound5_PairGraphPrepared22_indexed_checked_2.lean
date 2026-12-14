-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared22.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.679707+00:00
-- url     : https://prove2.me/submissions/b5cc4e4d-5c78-4322-91e8-ab5ef3d70897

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
import Definitions.hex_c2.hex_09.Def_D1Bound5_SmallPairGraphInputs22_Definitions_001
import Definitions.hex_ab.hex_8d.Def_D1Bound5_SmallPairGraphInputs22_Definitions_002
import Definitions.hex_52.hex_c7.Def_D1Bound5_SmallPairGraphWitnessData22_Definitions_001
import Definitions.hex_8d.hex_af.Def_D1Bound5_SmallPairGraphWitnessData22_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared22
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_22 smallPairB_22 anchorRoot
      (10^1100) smallPairClosure_22 witnesses destinations = true := by
  first | rfl | decide
