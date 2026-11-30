-- Prove2me | solution 1 for D1Bound5.smallPairClosure_48_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:12:59.944767+00:00
-- url     : https://prove2.me/submissions/7c2455b3-b4ae-41db-90ad-641df972ad8e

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
import Definitions.hex_dc.hex_8b.Def_D1Bound5_SmallPairGraphInputs48_Definitions_001
import Definitions.hex_a9.hex_ed.Def_D1Bound5_SmallPairGraphWitnessData48_Definitions_001
import Definitions.hex_47.hex_f4.Def_D1Bound5_SmallPairGraphWitnessData48_Definitions_003
import Theorems.hex_44.hex_67.Thm_D1Bound5_PairGraphPrepared48_indexed_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared48



theorem _root_.solution :
    pairClosureBool smallPairA_48 smallPairB_48
      (10^1100) smallPairClosure_48 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_48 smallPairB_48 anchorRoot
    (10^1100) smallPairClosure_48 witnesses destinations PairGraphPrepared48.indexed_checked

end D1Bound5
end
