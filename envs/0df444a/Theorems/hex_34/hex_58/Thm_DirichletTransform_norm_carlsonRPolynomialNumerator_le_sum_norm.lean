-- Prove2me | Theorems.hex_34.hex_58.Thm_DirichletTransform_norm_carlsonRPolynomialNumerator_le_sum_norm
-- name    : DirichletTransform.norm_carlsonRPolynomialNumerator_le_sum_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:36.429061+00:00
-- url     : https://prove2.me/theorems/34589f77-1d02-5bbe-97e4-05236433cce7
-- title:
--   Dirichlet Transform: norm carlson RPolynomial Numerator le sum norm
-- statement:
--   The parameter majorant in 6.2-7 can be chosen to be the parameter norms themselves.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L66-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L66-L70

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.norm_carlsonRPolynomialNumerator_le_sum_norm (n : ℕ) (b z : ι → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖carlsonRPolynomialNumerator n b z‖ ≤
      (ascPochhammer ℝ n).eval (∑ i, ‖b i‖) * r ^ n := by sorry
