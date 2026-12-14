-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared32.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:16.042736+00:00
-- url     : https://prove2.me/submissions/95de5eef-1103-4e24-84fb-a8ccd8b3fdf8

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
import Definitions.hex_81.hex_2e.Def_D1Bound5_SmallPairGraphInputs32_Definitions
import Definitions.hex_ce.hex_ed.Def_D1Bound5_SmallPairGraphWitnessData32_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared32
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_32 smallPairB_32 anchorRoot
      (10^1100) smallPairClosure_32 witnesses destinations = true := by
  first | rfl | decide
