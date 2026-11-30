-- Prove2me | Theorems.hex_47.hex_88.Thm_DirichletTransform_tendsto_carlsonRIntegral_confluent
-- name    : DirichletTransform.tendsto_carlsonRIntegral_confluent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:26.203967+00:00
-- url     : https://prove2.me/theorems/47882895-8518-5dd4-959b-f3ca6f62e7f7
-- title:
--   Dirichlet Transform: tendsto carlson RIntegral confluent
-- statement:
--   Carlson's confluence theorem 5.10-1 for the native unregularized integrals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L138-L144
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L138-L144

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.tendsto_carlsonRIntegral_confluent (b z : ι → ℂ)
    (hb : b ∈ mvBetaConvergent) :
    Tendsto (fun n : ℕ ↦ carlsonRIntegral (n : ℂ) b
        (carlsonConfluentVariables n z)) atTop
      (𝓝 (carlsonSIntegral b z)) := by sorry
