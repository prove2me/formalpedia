-- Prove2me | Theorems.hex_2f.hex_49.Thm_PeterfalviProblem_mem_normalizer_zpowers_of_inv_self
-- name    : PeterfalviProblem.mem_normalizer_zpowers_of_inv_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:42:47.245603+00:00
-- url     : https://prove2.me/theorems/2f49fc7f-4e49-4b7c-aa48-1ad14496b68e
-- title:
--   Peterfalvi Problem: mem normalizer zpowers of inv self
-- statement:
--   If `x⁻¹ = x` and `x g x⁻¹ ∈ ⟨g⟩`, then `x` normalizes `⟨g⟩`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L70-L78
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L70-L78

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise

theorem PeterfalviProblem.mem_normalizer_zpowers_of_inv_self {G : Type*} [Group G] {x g : G} (hx : x⁻¹ = x)
    (h : x * g * x⁻¹ ∈ Subgroup.zpowers g) :
    x ∈ Subgroup.normalizer ((Subgroup.zpowers g : Subgroup G) : Set G) := by sorry
