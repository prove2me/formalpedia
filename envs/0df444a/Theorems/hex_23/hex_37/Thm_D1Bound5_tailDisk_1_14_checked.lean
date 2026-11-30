-- Prove2me | Theorems.hex_23.hex_37.Thm_D1Bound5_tailDisk_1_14_checked
-- name    : D1Bound5.tailDisk_1_14_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:52:59.190511+00:00
-- url     : https://prove2.me/theorems/2337baaf-eb33-476d-84c5-f618c57a63a1
-- title:
--   Tail Disk 1 14 checked
-- statement:
--   No external execution or native-evaluation axiom is used.
-- source:
--   D1Bound5/SmallTailAllData.lean, lines 457-459, SHA-256 b043adcb34167ee12d7125095cb2fb5aa023d0064768e88ccfe344b7e38716d1. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_75.hex_a4.Def_D1Bound5_SmallTailAllData_Definitions
import Definitions.hex_14.hex_bd.Def_D1Bound5_SmallTailExplicit_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000






















































































































































































































theorem _root_.D1Bound5.tailDisk_1_14_checked : tailListBool tailDisk_1_14 = true := by sorry













end D1Bound5
end
