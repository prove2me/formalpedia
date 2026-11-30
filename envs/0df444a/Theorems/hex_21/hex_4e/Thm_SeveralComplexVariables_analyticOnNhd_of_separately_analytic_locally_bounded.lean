-- Prove2me | Theorems.hex_21.hex_4e.Thm_SeveralComplexVariables_analyticOnNhd_of_separately_analytic_locally_bounded
-- name    : SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:23.414054+00:00
-- url     : https://prove2.me/theorems/214e45d9-aa50-4358-b5a5-48209c0989b0
-- title:
--   Several Complex Variables: analytic On Nhd of separately analytic locally bounded
-- statement:
--   **Locally bounded Osgood theorem.** Joint continuity need not be assumed when a
--   separately holomorphic map is locally bounded on its open domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L135-L144
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L135-L144

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    (hb : ∀ c ∈ U, ∃ M : ℝ, ∀ᶠ z in 𝓝 c, ‖f z‖ ≤ M) : AnalyticOnNhd ℂ f U := by sorry
