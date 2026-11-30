-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_32_growth
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:43:05.499508+00:00
-- url     : https://prove2.me/submissions/468c273b-faf3-4ecd-83fa-c45fc7167edb

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_1c.hex_a0.Def_D1Bound5_OneSmallFourthData5_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Theorems.hex_93.hex_34.Thm_D1Bound5_oneSmallDisk_300_1_1_eq
import Theorems.hex_3e.hex_3f.Thm_D1Bound5_oneSmallFourthGrowth_of_checked
import Theorems.hex_b3.hex_4c.Thm_D1Bound5_oneSmallFourth_32_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000






theorem _root_.solution (z : QuadInt 1 1)
    (hz : z.norm < oneSmallTripleCutoff_32)
    (ha : ∃ q, q*q = oneSmallPairA_23*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_23*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_32*z+1) :
    z.norm ≤ 4*oneSmallPairB_23.norm*oneSmallTripleS_32.norm := by
  apply oneSmallFourthGrowth_of_checked (by decide)
    oneSmallPairA_23 oneSmallPairB_23 oneSmallTripleS_32
    (by decide) (by decide) oneSmallTripleCutoff_32 (by decide)
    oneSmallDisk_300_1_1 ?_ oneSmallFourth_32_checked z hz ha hb hs
  intro q hq; rw [oneSmallDisk_300_1_1_eq, List.mem_toFinset] at hq; exact hq


















































end D1Bound5
end
