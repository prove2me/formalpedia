-- Prove2me | Theorems.hex_32.hex_f5.Thm_PeterfalviProblem_primeLineGenerator_mem
-- name    : PeterfalviProblem.primeLineGenerator_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:23.554403+00:00
-- url     : https://prove2.me/theorems/32f5a5e2-31d2-4eb1-81af-b7dcc5f51c5a
-- title:
--   Peterfalvi Problem: prime Line Generator mem
-- statement:
--   The element `x = inl 1` lies in `P₀`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L57-L58
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L57-L58

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.primeLineGenerator_mem : primeLineGenerator p q ∈ primeLine p q := by sorry
