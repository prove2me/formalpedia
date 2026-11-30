-- Prove2me | Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr
-- name    : ProbabilityTheory.regDirichletIntegral_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:35.201236+00:00
-- url     : https://prove2.me/theorems/1ca10ef9-a992-470b-928c-a69c56b1f305
-- title:
--   Probability Theory: reg Dirichlet Integral congr
-- statement:
--   The integral of `f` depends only on the values of `f` on the standard Simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L221-L230
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L221-L230

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.regDirichletIntegral_congr
    (b : ι → ℂ) {f g : (ι → ℝ) → ℂ}
    (hfg : Set.EqOn f g (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regDirichletIntegral b f =
      regDirichletIntegral b g := by sorry
