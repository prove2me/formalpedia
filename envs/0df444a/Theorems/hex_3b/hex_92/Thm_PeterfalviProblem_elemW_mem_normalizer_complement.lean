-- Prove2me | Theorems.hex_3b.hex_92.Thm_PeterfalviProblem_elemW_mem_normalizer_complement
-- name    : PeterfalviProblem.elemW_mem_normalizer_complement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:23.690713+00:00
-- url     : https://prove2.me/theorems/3b9212c1-0fb9-5a0a-835e-f04fdcac5902
-- title:
--   Peterfalvi Problem: elem W mem normalizer complement
-- statement:
--   The Weyl element normalizes `σ(U)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L369-L379
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L369-L379

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise

theorem PeterfalviProblem.elemW_mem_normalizer_complement (q : ℕ) (hq : q ≠ 0) :
    SL2.elemW ∈ Subgroup.normalizer
      (((normOneFrobeniusComplement 2 q).map (sigmaSL2 q hq) :
          Subgroup (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) :
        Set (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) := by sorry
