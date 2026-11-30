-- Prove2me | Theorems.hex_42.hex_08.Thm_DirichletTransform_tendsto_regCarlsonRIntegral_confluent
-- name    : DirichletTransform.tendsto_regCarlsonRIntegral_confluent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:29.460757+00:00
-- url     : https://prove2.me/theorems/420855df-b574-5335-8a4f-ffa0a3d258a0
-- title:
--   Dirichlet Transform: tendsto reg Carlson RIntegral confluent
-- statement:
--   Carlson's confluence theorem 5.10-1 for the native regularized integrals: natural-power
--   `R` functions with variables coalescing at `1` converge to the `S` function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L99-L135
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L99-L135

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

theorem DirichletTransform.tendsto_regCarlsonRIntegral_confluent (b z : ι → ℂ)
    (hb : b ∈ mvBetaConvergent) :
    Tendsto (fun n : ℕ ↦ regCarlsonRIntegral (n : ℂ) b
        (carlsonConfluentVariables n z)) atTop
      (𝓝 (regCarlsonSIntegral b z)) := by sorry
