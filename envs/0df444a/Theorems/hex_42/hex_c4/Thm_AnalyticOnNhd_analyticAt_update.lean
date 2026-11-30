-- Prove2me | Theorems.hex_42.hex_c4.Thm_AnalyticOnNhd_analyticAt_update
-- name    : AnalyticOnNhd.analyticAt_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:07.436704+00:00
-- url     : https://prove2.me/theorems/42c48101-9c3b-4c38-a705-0ede0ddcbf1f
-- title:
--   Analytic On Nhd: analytic At update
-- statement:
--   Holomorphy restricts to each coordinate slice.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L73-L79
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L73-L79

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem AnalyticOnNhd.analyticAt_update {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) {z : ι → ℂ} (hz : z ∈ U) (i : ι) :
    AnalyticAt ℂ (fun w => f (update z i w)) (z i) := by sorry
