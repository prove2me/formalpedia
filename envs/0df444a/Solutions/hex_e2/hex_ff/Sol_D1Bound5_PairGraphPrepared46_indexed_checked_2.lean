-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared46.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.120053+00:00
-- url     : https://prove2.me/submissions/9ad5299c-63ad-484f-a187-2df15657d000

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
import Definitions.hex_fb.hex_8c.Def_D1Bound5_SmallPairGraphInputs46_Definitions_001
import Definitions.hex_db.hex_4f.Def_D1Bound5_SmallPairGraphWitnessData46_Definitions_001
import Definitions.hex_d8.hex_72.Def_D1Bound5_SmallPairGraphWitnessData46_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared46
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_46 smallPairB_46 anchorRoot
      (10^1100) smallPairClosure_46 witnesses destinations = true := by
  first | rfl | decide
