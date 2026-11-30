-- Prove2me | Theorems.hex_23.hex_11.Thm_DirichletTransform_IsRegCarlsonContinuation_hasSum_taylor
-- name    : DirichletTransform.IsRegCarlsonContinuation.hasSum_taylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:55:51.296498+00:00
-- url     : https://prove2.me/theorems/2311a598-3cc1-5ef3-94bd-6adc1632bc91
-- title:
--   Is Reg Carlson Continuation: has Sum taylor
-- statement:
--   The convergent R-polynomial Taylor series represents every continued average,
--   including at exceptional total parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L170-L177
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L170-L177

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.hasSum_taylor {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : ι → ℂ} (hz : ‖fun i => z i - A‖ < R)
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G) (b : ι → ℂ) :
    HasSum (fun n => (iteratedDeriv n f A / n.factorial) *
      regCarlsonR n (fun i => z i - A) b) (G b) := by sorry
