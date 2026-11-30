-- Prove2me | Theorems.hex_06.hex_47.Thm_analyticOnNhd_eq_of_eqOn_posReal
-- name    : analyticOnNhd_eq_of_eqOn_posReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:25:45.314651+00:00
-- url     : https://prove2.me/theorems/064763ab-e88b-4781-ad39-ae455cc27701
-- title:
--   analytic On Nhd eq of eq On pos Real: analytic On Nhd eq of eq On pos Real
-- statement:
--   Two entire functions of one complex variable which agree at every positive real number agree
--   everywhere.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean#L55-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean#L55-L62

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Topology
public section
noncomputable section

theorem analyticOnNhd_eq_of_eqOn_posReal {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hG : AnalyticOnNhd ℂ G univ)
    (hEq : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ)) : F = G := by sorry
