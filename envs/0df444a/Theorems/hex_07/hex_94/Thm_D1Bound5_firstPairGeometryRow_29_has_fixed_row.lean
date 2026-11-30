-- Prove2me | Theorems.hex_07.hex_94.Thm_D1Bound5_firstPairGeometryRow_29_has_fixed_row
-- name    : D1Bound5.firstPairGeometryRow_29_has_fixed_row
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:18:38.919853+00:00
-- url     : https://prove2.me/theorems/0794bfef-9e4e-461b-a9c5-ddbbc936d064
-- title:
--   First Pair Geometry Row 29 has fixed row
-- statement:
--   Auxiliary result `firstPairGeometryRow_29_has_fixed_row` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairGeometryFixedRows.lean, lines 194-198, SHA-256 84225093eb3f30b90e3cc61b11e72d39cd0cb1bab3442a3d330db9c6b02d9f97. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_d6.hex_92.Def_D1Bound5_FirstPairGeometryData_Definitions_001
import Definitions.hex_65.hex_73.Def_D1Bound5_FirstPairGeometryFixedRows_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002

section
namespace D1Bound5





set_option maxRecDepth 100000
set_option maxHeartbeats 0



























































theorem _root_.D1Bound5.firstPairGeometryRow_29_has_fixed_row :
    ∃ r ∈ oneSmallCutoffRows, FirstPairGeometryMatches firstPairGeometryRow_29 r := by sorry

























end D1Bound5
end
