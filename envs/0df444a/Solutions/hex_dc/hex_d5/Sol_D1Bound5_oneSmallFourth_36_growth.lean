-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_36_growth
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:43:06.976319+00:00
-- url     : https://prove2.me/submissions/5552e6af-da82-4b29-9b55-90cd0e4d5583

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
import Theorems.hex_56.hex_52.Thm_D1Bound5_oneSmallDisk_300_0_5_eq
import Theorems.hex_3e.hex_3f.Thm_D1Bound5_oneSmallFourthGrowth_of_checked
import Theorems.hex_43.hex_7e.Thm_D1Bound5_oneSmallFourth_36_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000


































theorem _root_.solution (z : QuadInt 0 5)
    (hz : z.norm < oneSmallTripleCutoff_36)
    (ha : ∃ q, q*q = oneSmallPairA_26*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_26*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_36*z+1) :
    z.norm ≤ 4*oneSmallPairB_26.norm*oneSmallTripleS_36.norm := by
  apply oneSmallFourthGrowth_of_checked (by decide)
    oneSmallPairA_26 oneSmallPairB_26 oneSmallTripleS_36
    (by decide) (by decide) oneSmallTripleCutoff_36 (by decide)
    oneSmallDisk_300_0_5 ?_ oneSmallFourth_36_checked z hz ha hb hs
  intro q hq; rw [oneSmallDisk_300_0_5_eq, List.mem_toFinset] at hq; exact hq






















end D1Bound5
end
