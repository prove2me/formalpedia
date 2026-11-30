-- Prove2me | Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare
-- name    : PeterfalviProblem.mem_normOneUnits_iff_isSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:30:28.478433+00:00
-- url     : https://prove2.me/theorems/3203b4a0-d833-517b-898f-71f24cd8cb34
-- title:
--   Peterfalvi Problem: mem norm One Units iff is Square
-- statement:
--   For `p = 3`, the norm-one units are the nonzero squares. The norm
--   `N(x) = ∏_{i<q} x^{3^i}` is the power `x^{(3^q - 1)/2}`, so this is Euler's criterion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L129-L149
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L129-L149

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
variable {p q}

theorem PeterfalviProblem.mem_normOneUnits_iff_isSquare [Fact p.Prime] (hp : p = 3) (hq : q ≠ 0)
    (u : (GaloisField p q)ˣ) :
    u ∈ normOneUnits p q ↔ IsSquare ((u : GaloisField p q)) := by sorry
