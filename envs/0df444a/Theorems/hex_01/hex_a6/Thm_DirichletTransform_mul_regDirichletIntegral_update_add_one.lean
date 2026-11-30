-- Prove2me | Theorems.hex_01.hex_a6.Thm_DirichletTransform_mul_regDirichletIntegral_update_add_one
-- name    : DirichletTransform.mul_regDirichletIntegral_update_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:39:28.289152+00:00
-- url     : https://prove2.me/theorems/01a622e4-19a5-569d-84c9-6f27eba585d6
-- title:
--   Dirichlet Transform: mul reg Dirichlet Integral update add one
-- statement:
--   Compatibility spelling for the integral parameter-shift lemma.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L100-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L100-L104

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

theorem DirichletTransform.mul_regDirichletIntegral_update_add_one {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (i : ι) (f : (ι → ℝ) → ℂ) :
    b i * regDirichletIntegral (Function.update b i (b i + 1)) f =
      regDirichletIntegral b (fun u ↦ (u i : ℂ) * f u) := by sorry
