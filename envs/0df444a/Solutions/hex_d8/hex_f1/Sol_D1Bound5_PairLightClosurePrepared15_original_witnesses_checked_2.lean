-- Prove2me | solution 2 for D1Bound5.PairLightClosurePrepared15.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.5977+00:00
-- url     : https://prove2.me/submissions/d660db17-6d7e-47d2-bc2f-204c51873a4a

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
import Definitions.hex_70.hex_ae.Def_D1Bound5_SmallPairGraphInputs15_Definitions_001
import Definitions.hex_4d.hex_93.Def_D1Bound5_SmallPairGraphInputs15_Definitions_002
import Definitions.hex_c8.hex_1d.Def_D1Bound5_SmallPairGraphWitnessData15_Definitions_001
import Definitions.hex_4a.hex_a5.Def_D1Bound5_SmallPairGraphWitnessData15_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairIndexedWitnessesCheckedBool smallPairA_15 smallPairB_15 PairGraphPrepared15.anchorRoot
      (10^1100) smallPairClosure_15 PairGraphPrepared15.witnesses PairGraphPrepared15.destinations = true := by
  first | rfl | decide
