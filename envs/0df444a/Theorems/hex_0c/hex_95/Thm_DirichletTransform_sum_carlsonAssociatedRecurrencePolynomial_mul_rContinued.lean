-- Prove2me | Theorems.hex_0c.hex_95.Thm_DirichletTransform_sum_carlsonAssociatedRecurrencePolynomial_mul_rContinued
-- name    : DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:44:59.365671+00:00
-- url     : https://prove2.me/theorems/0c9529b5-ece8-5544-a671-2b9b31435a62
-- title:
--   Dirichlet Transform: sum carlson Associated Recurrence Polynomial mul r Continued
-- statement:
--   Carlson 8.4-1 for the continued regularized R-function, with arbitrary
--   complex exponent and Dirichlet parameters, including zeros of the recurrence
--   coefficients. Nodes remain in the existing right-half-plane domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ContinuedRecurrence.lean#L29-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ContinuedRecurrence.lean#L29-L49

module
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_c8.hex_f1.Def_Carlson_R_ContinuedRecurrence
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rContinued
    (a : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
        regCarlsonRContinued (-a - n) z hz b = 0 := by sorry
