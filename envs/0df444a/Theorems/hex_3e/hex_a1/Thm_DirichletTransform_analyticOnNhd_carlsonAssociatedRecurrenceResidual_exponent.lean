-- Prove2me | Theorems.hex_3e.hex_a1.Thm_DirichletTransform_analyticOnNhd_carlsonAssociatedRecurrenceResidual_exponent
-- name    : DirichletTransform.analyticOnNhd_carlsonAssociatedRecurrenceResidual_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:40:56.180707+00:00
-- url     : https://prove2.me/theorems/3ea1b0b2-caf3-5b6f-abca-4311b3a3a948
-- title:
--   Dirichlet Transform: analytic On Nhd carlson Associated Recurrence Residual exponent
-- statement:
--   The division-free recurrence residual is entire in its exponent parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L36-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L36-L51

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonAssociatedRecurrenceResidual_exponent
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun a ↦ carlsonAssociatedRecurrenceResidual a b z) Set.univ := by sorry
