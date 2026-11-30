-- Prove2me | Theorems.hex_33.hex_74.Thm_DirichletTransform_mul_regDirichletDensity_addDirichletUnit
-- name    : DirichletTransform.mul_regDirichletDensity_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:10.199764+00:00
-- url     : https://prove2.me/theorems/3374258d-47b2-4e78-8a25-37338a14530c
-- title:
--   Dirichlet Transform: mul reg Dirichlet Density add Dirichlet Unit
-- statement:
--   Increasing one Dirichlet parameter by one multiplies the regularized density by the
--   corresponding simplex coordinate, up to the factor `b i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L43-L76
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L43-L76

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mul_regDirichletDensity_addDirichletUnit {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (i : ι) (u : ι → ℝ) :
    b i * regDirichletDensity (addDirichletUnit b i) u =
      (u i : ℂ) * regDirichletDensity b u := by sorry
