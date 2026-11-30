-- Prove2me | Theorems.hex_39.hex_0f.Thm_PeterfalviProblem_map_primeLine_sigmaSL2_le_normalizer
-- name    : PeterfalviProblem.map_primeLine_sigmaSL2_le_normalizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:49.791265+00:00
-- url     : https://prove2.me/theorems/390fd27a-9197-42f6-a160-c9ea00547146
-- title:
--   Peterfalvi Problem: map prime Line sigma SL2 le normalizer
-- statement:
--   `σ(P₀) = ⟨[[1, 1], [0, 1]]⟩` normalizes `Q = ⟨y⟩`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L382-L391
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L382-L391

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise

theorem PeterfalviProblem.map_primeLine_sigmaSL2_le_normalizer (q : ℕ) (hq : q ≠ 0) :
    (primeLine 2 q).map (sigmaSL2 q hq) ≤ Subgroup.normalizer
      ((Subgroup.zpowers (SL2.elemY (F := GaloisField 2 q))) :
        Set (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) := by sorry
