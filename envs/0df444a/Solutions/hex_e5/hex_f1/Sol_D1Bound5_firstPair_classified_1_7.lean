-- Prove2me | solution 1 for D1Bound5.firstPair_classified_1_7
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:25:51.528989+00:00
-- url     : https://prove2.me/submissions/a215535a-10af-44e0-8c72-4a20d566ee7b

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
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
import Theorems.hex_7b.hex_66.Thm_D1Bound5_firstPairClassified_of_checked
import Theorems.hex_e2.hex_ba.Thm_D1Bound5_firstPair_1_7_checked
import Theorems.hex_f3.hex_3c.Thm_D1Bound5_smallDisk_1_7_eq

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000







































































































































theorem _root_.solution
    (a b : QuadInt 1 7) (hnorm : FirstPairNorms a b) (hroot : ∃ q, q*q = a*b+1) :
    (a = 1 ∧ b = 3) ∨ (a = -1 ∧ b = -3) ∨ firstPairCoordinates a b ∈ firstPairTable 1 7 := by
  apply firstPairClassified_of_checked (by decide) smallDisk_1_7 smallDisk_1_7
    (firstPairTable 1 7) ?_ ?_ firstPair_1_7_checked a b hnorm hroot
  all_goals intro q hq; rw [smallDisk_1_7_eq, List.mem_toFinset] at hq; exact hq







end D1Bound5
end
