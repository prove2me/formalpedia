-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared42.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.781508+00:00
-- url     : https://prove2.me/submissions/d8a93553-1ee4-4d7e-86de-ddd9531d1ab9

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
import Mathlib.Data.List.Basic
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
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_2c.hex_8f.Def_D1Bound5_SmallPairGraphData42_Definitions_001
import Definitions.hex_4c.hex_5c.Def_D1Bound5_SmallPairGraphData42_Definitions_002
import Definitions.hex_af.hex_3e.Def_D1Bound5_SmallPairGraphData42_Definitions_004
import Definitions.hex_e2.hex_d2.Def_D1Bound5_SmallPairGraphData42_Definitions_006
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open QuadInt
open PairGraphPrepared42
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_42 smallPairB_42 anchorRoot
      (10^1100) smallPairClosure_42 witnesses destinations = true := by
  first | rfl | decide
