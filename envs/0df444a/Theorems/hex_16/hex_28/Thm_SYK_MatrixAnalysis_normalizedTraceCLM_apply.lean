-- Prove2me | Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
-- name    : SYK.MatrixAnalysis.normalizedTraceCLM_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:00.98357+00:00
-- url     : https://prove2.me/theorems/1628cfb0-2c32-4df5-b31f-0e8bf0da5b4e
-- title:
--   Matrix Analysis: normalized Trace CLM apply
-- statement:
--   The Matrix Analysis construction uses the normalized Trace CLM apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L321-L323
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L321-L323

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
omit [DecidableEq n]

theorem SYK.MatrixAnalysis.normalizedTraceCLM_apply (A : Matrix n n 𝕜) :
    normalizedTraceCLM A = normalizedTrace A := by sorry
