-- Prove2me | solution 1 for D1Bound5.firstPairTable_0_1_orbits
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:16:03.536665+00:00
-- url     : https://prove2.me/submissions/a16dc2e3-f2cf-4e5c-960b-18c831519370

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000







































theorem _root_.solution :
    firstPairs_0_1.toFinset = firstPairRepresentatives_0_1.biUnion (firstPairOrbit 0) := by
  decide +kernel







































































































end D1Bound5
end
