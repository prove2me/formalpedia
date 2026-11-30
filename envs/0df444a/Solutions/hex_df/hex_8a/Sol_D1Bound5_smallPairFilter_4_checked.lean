-- Prove2me | solution 1 for D1Bound5.smallPairFilter_4_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:49:23.258002+00:00
-- url     : https://prove2.me/submissions/5766a91a-fb3e-4639-af07-81ded135eb6c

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
import Definitions.hex_31.hex_0e.Def_D1Bound5_SmallPairGraphCheck_Definitions
import Definitions.hex_41.hex_bf.Def_D1Bound5_SmallPairGraphInputs4_Definitions_001
import Definitions.hex_f2.hex_a5.Def_D1Bound5_SmallPairGraphInputs4_Definitions_002
import Definitions.hex_eb.hex_71.Def_D1Bound5_SmallPairGraphInputs4_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    largePairVertices smallPairA_4 smallPairB_4 smallPairClosure_4 = smallPairLarge_4 := by
  decide +kernel



end D1Bound5
end
