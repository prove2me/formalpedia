-- Prove2me | Theorems.hex_34.hex_32.Thm_DirichletTransform_sum_carlsonAssociatedRecurrenceJointPolynomial_mul_rSlit
-- name    : DirichletTransform.sum_carlsonAssociatedRecurrenceJointPolynomial_mul_rSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:03.319764+00:00
-- url     : https://prove2.me/theorems/343220eb-873f-4001-ab3a-67147b39d7ee
-- title:
--   Dirichlet Transform: sum carlson Associated Recurrence Joint Polynomial mul r Slit
-- statement:
--   The same polynomial family gives the R-relation for every parameter and slit node.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointRecurrence.lean#L28-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointRecurrence.lean#L28-L36

module
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
public import Definitions.hex_76.hex_02.Def_Carlson_R_JointRecurrence
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonAssociatedRecurrenceJointPolynomial_mul_rSlit
    (a : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrenceJointPolynomial n).eval (carlsonRecurrencePoint a b z) *
        regCarlsonRSlit (-a - n) b z = 0 := by sorry
