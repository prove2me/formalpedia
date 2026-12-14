-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared44.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.959331+00:00
-- url     : https://prove2.me/submissions/4e65bfa0-f0b3-48aa-a9f7-dc9befb02938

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
import Definitions.hex_e1.hex_ce.Def_D1Bound5_SmallPairGraphData44_Definitions_001
import Definitions.hex_f3.hex_59.Def_D1Bound5_SmallPairGraphData44_Definitions_002
import Definitions.hex_e2.hex_e4.Def_D1Bound5_SmallPairGraphData44_Definitions_003
import Definitions.hex_97.hex_05.Def_D1Bound5_SmallPairGraphData44_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open QuadInt
open PairGraphPrepared44
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_44 smallPairB_44 anchorRoot
      (10^1100) smallPairClosure_44 witnesses destinations = true := by
  first | rfl | decide
