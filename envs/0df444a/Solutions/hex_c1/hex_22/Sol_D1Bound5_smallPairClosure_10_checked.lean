-- Prove2me | solution 1 for D1Bound5.smallPairClosure_10_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:13.371031+00:00
-- url     : https://prove2.me/submissions/981e695f-91dd-481b-8eab-7c6603b861da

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_77.hex_a8.Def_D1Bound5_SmallPairGraphInputs10_Definitions_001
import Definitions.hex_f4.hex_55.Def_D1Bound5_SmallPairGraphInputs10_Definitions_002
import Definitions.hex_97.hex_86.Def_D1Bound5_SmallPairGraphWitnessData10_Definitions_001
import Definitions.hex_7a.hex_41.Def_D1Bound5_SmallPairGraphWitnessData10_Definitions_003
import Definitions.hex_67.hex_67.Def_D1Bound5_SmallPairPureClosureData10Destinations_Definitions
import Definitions.hex_5e.hex_78.Def_D1Bound5_SmallPairPureClosureData10_Definitions
import Theorems.hex_cc.hex_1d.Thm_D1Bound5_PairGraphPrepared10_indexed_coverage_checked
import Theorems.hex_f3.hex_74.Thm_D1Bound5_PairLightClosurePrepared10_original_witnesses_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts

section
namespace D1Bound5.PairLightClosurePrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0










theorem original_indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_10 smallPairB_10 PairGraphPrepared10.anchorRoot
      (10^1100) smallPairClosure_10 PairGraphPrepared10.witnesses PairGraphPrepared10.destinations = true :=
  pairClosureIndexedWitnessBool_of_checked_parts smallPairA_10 smallPairB_10
    PairGraphPrepared10.anchorRoot (10^1100) smallPairClosure_10
    PairGraphPrepared10.witnesses PairGraphPrepared10.destinations
    PairGraphPrepared10.indexed_coverage_checked original_witnesses_checked

end D1Bound5.PairLightClosurePrepared10
end

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared10

theorem PairGraphPrepared10.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_10 smallPairB_10 anchorRoot
      (10^1100) smallPairClosure_10 witnesses destinations = true := by
  exact PairLightClosurePrepared10.original_indexed_checked

theorem _root_.solution :
    pairClosureBool smallPairA_10 smallPairB_10
      (10^1100) smallPairClosure_10 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_10 smallPairB_10 anchorRoot
    (10^1100) smallPairClosure_10 witnesses destinations PairGraphPrepared10.indexed_checked

end D1Bound5
end
