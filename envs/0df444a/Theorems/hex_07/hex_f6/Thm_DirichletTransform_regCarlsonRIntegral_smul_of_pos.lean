-- Prove2me | Theorems.hex_07.hex_f6.Thm_DirichletTransform_regCarlsonRIntegral_smul_of_pos
-- name    : DirichletTransform.regCarlsonRIntegral_smul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:50:02.550546+00:00
-- url     : https://prove2.me/theorems/07f68e5f-5d40-57b6-b073-6ba92fddb017
-- title:
--   Dirichlet Transform: reg Carlson RIntegral smul of pos
-- statement:
--   Carlson's homogeneity formula 5.9-3 for the native regularized integral, stated with
--   positive real scaling so that Mathlib's principal branch is preserved.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L339-L349
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L339-L349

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

theorem DirichletTransform.regCarlsonRIntegral_smul_of_pos (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {a : ℝ} (ha : 0 < a) :
    regCarlsonRIntegral t b (fun i ↦ (a : ℂ) * z i) =
      (a : ℂ) ^ t * regCarlsonRIntegral t b z := by sorry
