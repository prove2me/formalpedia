-- Prove2me | Theorems.hex_09.hex_2e.Thm_PeterfalviProblem_sigmaSL2_inr
-- name    : PeterfalviProblem.sigmaSL2_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:04.404961+00:00
-- url     : https://prove2.me/theorems/092e78cf-92a4-4725-9e50-56dea6aad341
-- title:
--   Peterfalvi Problem: sigma SL2 inr
-- statement:
--   The Peterfalvi Problem construction uses the sigma SL2 inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L326-L329
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L326-L329

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)

theorem PeterfalviProblem.sigmaSL2_inr (hq : q ≠ 0) (u : normOneUnits 2 q) :
    sigmaSL2 q hq (SemidirectProduct.inr u) =
      SL2.torus (sqrtHom q (u : (GaloisField 2 q)ˣ)) := by sorry
