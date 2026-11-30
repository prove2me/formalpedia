-- Prove2me | Theorems.hex_26.hex_b5.Thm_AnalyticOnNhd_wirtingerDeriv_eq_partialDeriv
-- name    : AnalyticOnNhd.wirtingerDeriv_eq_partialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:09:45.536646+00:00
-- url     : https://prove2.me/theorems/26b57f5f-15cc-5f90-8d83-2a3b971d4be8
-- title:
--   Analytic On Nhd: wirtinger Deriv eq partial Deriv
-- statement:
--   For holomorphic functions the holomorphic Wirtinger derivative agrees with the
--   complex coordinate derivative `partialDeriv`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L99-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L99-L108

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem AnalyticOnNhd.wirtingerDeriv_eq_partialDeriv {U : Set (ι → ℂ)}
    {f : (ι → ℂ) → F} (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    {z : ι → ℂ} (hz : z ∈ U) (i : ι) : wirtingerDeriv i f z = SeveralComplexVariables.partialDeriv i f z := by sorry
