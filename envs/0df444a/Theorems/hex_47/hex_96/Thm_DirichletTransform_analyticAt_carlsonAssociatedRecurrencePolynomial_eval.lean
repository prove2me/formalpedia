-- Prove2me | Theorems.hex_47.hex_96.Thm_DirichletTransform_analyticAt_carlsonAssociatedRecurrencePolynomial_eval
-- name    : DirichletTransform.analyticAt_carlsonAssociatedRecurrencePolynomial_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:18.425763+00:00
-- url     : https://prove2.me/theorems/479646cb-960a-4887-b975-b879a55fafa3
-- title:
--   Dirichlet Transform: analytic At carlson Associated Recurrence Polynomial eval
-- statement:
--   Polynomial recurrence coefficients depend analytically on analytic parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L232-L254
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L232-L254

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

theorem DirichletTransform.analyticAt_carlsonAssociatedRecurrencePolynomial_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {a a' : E → ℂ} {b : E → ι → ℂ}
    (ha : AnalyticAt ℂ a x) (ha' : AnalyticAt ℂ a' x)
    (hb : ∀ i, AnalyticAt ℂ (fun y ↦ b y i) x) (n : ℕ) (z : ι → ℂ) :
    AnalyticAt ℂ (fun y ↦ (carlsonAssociatedRecurrencePolynomial n
      (a y) (a' y) (b y)).eval z) x := by sorry
