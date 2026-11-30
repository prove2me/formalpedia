-- Prove2me | Theorems.hex_01.hex_1b.Thm_D1Bound5_smallPairs_0_3_checked
-- name    : D1Bound5.smallPairs_0_3_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:35:57.308326+00:00
-- url     : https://prove2.me/theorems/011babb3-5744-4404-92dc-09b7367a8579
-- title:
--   Small Pairs 0 3 checked
-- statement:
--   Auxiliary result `smallPairs_0_3_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairClassificationData.lean, lines 352-354, SHA-256 0479960d253f413b6231376d75e08d6895df49dd0720f2623e327fcef62f8410. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_a5.hex_20.Def_D1Bound5_SmallPairClassificationCheck_Definitions
import Definitions.hex_01.hex_08.Def_D1Bound5_SmallPairClassificationData_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000























































































theorem _root_.D1Bound5.smallPairs_0_3_checked :
    smallPairClassifiedBool smallDisk_0_3 (smallPairTable 0 3) = true := by sorry

























































end D1Bound5
end
