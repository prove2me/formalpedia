-- Prove2me | Theorems.hex_07.hex_39.Thm_DirichletTransform_cpow_carlsonAffineForm_smul
-- name    : DirichletTransform.cpow_carlsonAffineForm_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:01.321051+00:00
-- url     : https://prove2.me/theorems/073995c2-28cb-59f4-a033-3f0a79709b17
-- title:
--   Dirichlet Transform: cpow carlson Affine Form smul
-- statement:
--   Pointwise homogeneity of Carlson's power kernel for positive real scaling.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L321-L335
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L321-L335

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

theorem DirichletTransform.cpow_carlsonAffineForm_smul (t : ℂ) {a : ℝ} (ha : 0 < a)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm (fun i ↦ (a : ℂ) * z i) u ^ t =
      (a : ℂ) ^ t * carlsonAffineForm z u ^ t := by sorry
