-- Prove2me | Theorems.hex_3e.hex_78.Thm_D1Bound5_oneSmallFourth_1_checked
-- name    : D1Bound5.oneSmallFourth_1_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:42:33.262557+00:00
-- url     : https://prove2.me/theorems/3e78df6c-b13e-4a36-8ded-e401a9f035ef
-- title:
--   Finite fourth-element growth certificate
-- statement:
--   The finite fourth-element growth check succeeds for anchors `oneSmallPairA_0`, `oneSmallPairB_0`, `oneSmallTripleS_1`, cutoff `oneSmallTripleCutoff_1`, and root list `oneSmallDisk_300_0_1`. Every tested candidate below this cutoff that passes the three square conditions satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData1.lean, lines 31-34, SHA-256 fbe5d4af355a60f4a8c89a4d8ea6491dec3a75d17233e2ab145f623df38cf125. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_7a.hex_5f.Def_D1Bound5_OneSmallFourthData1_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000











theorem _root_.D1Bound5.oneSmallFourth_1_checked :
    oneSmallFourthGrowthBool oneSmallPairA_0 oneSmallPairB_0 oneSmallTripleS_1
      oneSmallTripleCutoff_1 oneSmallDisk_300_0_1 = true := by sorry













































end D1Bound5
end
