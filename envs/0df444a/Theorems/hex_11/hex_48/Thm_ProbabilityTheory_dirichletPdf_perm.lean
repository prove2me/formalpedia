-- Prove2me | Theorems.hex_11.hex_48.Thm_ProbabilityTheory_dirichletPdf_perm
-- name    : ProbabilityTheory.dirichletPdf_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:20.194232+00:00
-- url     : https://prove2.me/theorems/11488aa6-fc31-5cf4-b3ef-7ddd6af323bf
-- title:
--   Probability Theory: dirichlet Pdf perm
-- statement:
--   Simultaneously permuting the parameters and coordinates leaves the Dirichlet density
--   unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L282-L297
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L282-L297

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.dirichletPdf_perm (b : ι → ℝ) (σ : Equiv.Perm ι) (u : ι → ℝ) :
    dirichletPdf (b ∘ σ) (u ∘ σ) = dirichletPdf b u := by sorry
