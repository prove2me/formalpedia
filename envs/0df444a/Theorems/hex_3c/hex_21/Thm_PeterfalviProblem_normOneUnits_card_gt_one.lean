-- Prove2me | Theorems.hex_3c.hex_21.Thm_PeterfalviProblem_normOneUnits_card_gt_one
-- name    : PeterfalviProblem.normOneUnits_card_gt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:11.187745+00:00
-- url     : https://prove2.me/theorems/3c21a043-1d75-4554-bc56-910904641c4f
-- title:
--   Peterfalvi Problem: norm One Units card gt one
-- statement:
--   If `q > 1`, then `U` has more than one element: `|U| = 1 + p + ⋯ + p^{q-1} ≥ 1 + p`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L104-L114
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L104-L114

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

theorem PeterfalviProblem.normOneUnits_card_gt_one [Fact p.Prime] (hq : 1 < q) :
    1 < Nat.card (normOneUnits p q) := by sorry
