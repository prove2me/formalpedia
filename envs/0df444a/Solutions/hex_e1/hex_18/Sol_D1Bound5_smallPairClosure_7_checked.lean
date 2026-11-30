-- Prove2me | solution 1 for D1Bound5.smallPairClosure_7_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:30:40.401032+00:00
-- url     : https://prove2.me/submissions/6ba1d002-ea6b-4ec0-bed8-26fdd2dc034f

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
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a3.hex_eb.Def_D1Bound5_SmallPairGraphInputs7_Definitions_001
import Definitions.hex_b6.hex_ca.Def_D1Bound5_SmallPairGraphInputs7_Definitions_002
import Definitions.hex_be.hex_7f.Def_D1Bound5_SmallPairGraphWitnessData7_Definitions_001
import Definitions.hex_39.hex_a0.Def_D1Bound5_SmallPairGraphWitnessData7_Definitions_003
import Theorems.hex_5c.hex_b4.Thm_D1Bound5_PairGraphPrepared7_indexed_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared7



theorem _root_.solution :
    pairClosureBool smallPairA_7 smallPairB_7
      (10^1100) smallPairClosure_7 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_7 smallPairB_7 anchorRoot
    (10^1100) smallPairClosure_7 witnesses destinations PairGraphPrepared7.indexed_checked

end D1Bound5
end
