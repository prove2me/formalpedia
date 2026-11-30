-- Prove2me | Theorems.hex_1c.hex_7a.Thm_DirichletTransform_carlsonAssociatedRecurrenceCoeff_card
-- name    : DirichletTransform.carlsonAssociatedRecurrenceCoeff_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:43.903496+00:00
-- url     : https://prove2.me/theorems/1c7a3df4-78bd-4e6b-969b-5c5f6330cee6
-- title:
--   Dirichlet Transform: carlson Associated Recurrence Coeff card
-- statement:
--   Carlson's last coefficient has a removable singularity at `a' = card ι`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L136-L161
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L136-L161

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAssociatedRecurrenceCoeff_card [Nonempty ι]
    {a a' : ℂ} {b z : ι → ℂ}
    (hsum : a + a' = ∑ i, b i) (ha : a ≠ 0)
    (ha' : a' ≠ Fintype.card ι) :
    carlsonAssociatedRecurrenceCoeff (Fintype.card ι) a a' b z =
      -(ascPochhammer ℂ (Fintype.card ι - 1)).eval (a + 1) * ∏ i, z i := by sorry
