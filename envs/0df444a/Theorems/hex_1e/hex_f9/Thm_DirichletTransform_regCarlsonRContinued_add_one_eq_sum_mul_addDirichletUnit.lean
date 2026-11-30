-- Prove2me | Theorems.hex_1e.hex_f9.Thm_DirichletTransform_regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit
-- name    : DirichletTransform.regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:26:48.516835+00:00
-- url     : https://prove2.me/theorems/1ef95406-c36f-4f9e-a8d9-6350a4d89f2d
-- title:
--   Dirichlet Transform: reg Carlson RContinued add one eq sum mul add Dirichlet Unit
-- statement:
--   The second associated relation extends to all complex Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L266-L282
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L266-L282

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit
    (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (t + 1) z hz b =
      ∑ i, b i * z i * regCarlsonRContinued t z hz (addDirichletUnit b i) := by sorry
