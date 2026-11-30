-- Prove2me | Theorems.hex_16.hex_cf.Thm_PeterfalviProblem_primeLineGenerator_pow_p
-- name    : PeterfalviProblem.primeLineGenerator_pow_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:25.513662+00:00
-- url     : https://prove2.me/theorems/16cf773a-0011-524f-98d6-802c7a935ffa
-- title:
--   Peterfalvi Problem: prime Line Generator pow p
-- statement:
--   `x^p = 1`, because `F` has characteristic `p`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L61-L63
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L61-L63

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.primeLineGenerator_pow_p : (primeLineGenerator p q) ^ p = 1 := by sorry
