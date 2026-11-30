-- Prove2me | Theorems.hex_28.hex_e3.Thm_D1Bound5_firstPairGeometryRowsAt_covers_1_1
-- name    : D1Bound5.firstPairGeometryRowsAt_covers_1_1
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:46:40.342371+00:00
-- url     : https://prove2.me/theorems/28e37ec9-613d-4986-9e1b-3b00f2d91981
-- title:
--   First Pair Geometry Rows At covers 1 1
-- statement:
--   Auxiliary result `firstPairGeometryRowsAt_covers_1_1` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairGeometryData.lean, lines 413-415, SHA-256 ca79ea3d5261caa9f78a67579ed8bf7ee86ad2bdfe411217ba297b1a793cea9a. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_c1.hex_8f.Def_D1Bound5_FirstPairGeometryData_Definitions_002

section
namespace D1Bound5
open QuadInt



namespace FirstPairGeometryRow






























end FirstPairGeometryRow

set_option maxHeartbeats 0
set_option maxRecDepth 100000



















































































































































































theorem _root_.D1Bound5.firstPairGeometryRowsAt_covers_1_1 :
    firstPairRepresentatives_1_1 ⊆ (firstPairGeometryRowsAt 1 1).toFinset := by sorry











end D1Bound5
end
